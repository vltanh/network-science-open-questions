module

public import CubeWalk.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubeWalk

variable {ι : Type} [Fintype ι]

private lemma ip_nonneg (f : ι → ℝ) : 0 ≤ ip f f :=
  sum_nonneg fun _ _ => mul_self_nonneg _

private lemma ip_bound (f g : ι → ℝ) : ip f g ^ 2 ≤ ip f f * ip g g := by
  simpa only [ip, sq] using sum_mul_sq_le_sq_mul_sq univ f g

private lemma average_dot (D : (ι → ℝ) → ι → ℝ) (h : IsProjection D)
    (f u : ι → ℝ) : ip f (average D u) = ip f u - 4 / 3 * ip (D f) (D u) := by
  rw [← h]
  unfold average ip
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

private lemma average_norm (D : (ι → ℝ) → ι → ℝ) (h : IsProjection D)
    (u : ι → ℝ) :
    ip u u - ip (average D u) (average D u) = 8 / 9 * ip (D u) (D u) := by
  have h1 : ip (average D u) (average D u) =
      ip u u - 8 / 3 * ip u (D u) + 16 / 9 * ip (D u) (D u) := by
    unfold ip average
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h1, h u u]
  ring

/-- The change in correlation is controlled by the energy and norm loss. See `lem:step`. -/
theorem step {ι : Type} [Fintype ι] (D : (ι → ℝ) → ι → ℝ) (h : IsProjection D)
    (f u : ι → ℝ) :
    ip (average D u) (average D u) ≤ ip u u ∧
      (ip f u - ip f (average D u)) ^ 2 ≤
        (3 / 2 * cost D f) * (ip u u - ip (average D u) (average D u)) := by
  constructor
  · exact sub_nonneg.mp ((average_norm D h u).symm ▸
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 9) (ip_nonneg (D u)))
  · rw [average_dot D h, average_norm D h]
    unfold cost
    linarith [ip_bound (D f) (D u)]

/-- A telescoping bound for a product of face averages. See `thm:product`. -/
theorem trajectory {ι : Type} [Fintype ι] (D : ℕ → (ι → ℝ) → ι → ℝ)
    (z : ℕ → ι → ℝ) (f : ι → ℝ) (n : ℕ) (B : ℝ) (hf : ip f f = 1)
    (hz : z 0 = f) (hd : ∀ i < n, IsProjection (D i))
    (hs : ∀ i < n, z (i+1) = average (D i) (z i))
    (hb : ∑ i ∈ range n, cost (D i) f ≤ B) :
    1 - ip f (z n) ≤ loss B := by
  let e i := 3 / 2 * cost (D i) f
  let q i := ip (z i) (z i)
  let l i := ip f (z i)
  have en (i : ℕ) : 0 ≤ cost (D i) f := mul_nonneg (by norm_num) (ip_nonneg _)
  have b0 : 0 ≤ B := le_trans (sum_nonneg fun i _ => en i) hb
  have hs' (i : ℕ) (hi : i ∈ range n) :
      0 ≤ q i - q (i+1) ∧ (l i - l (i+1))^2 ≤ e i * (q i - q (i+1)) := by
    have lt := mem_range.mp hi
    unfold q l e
    rw [hs i lt]
    have pair := step (D i) (hd i lt) f (z i)
    exact ⟨sub_nonneg.mpr pair.1, pair.2⟩
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul (range n)
    (r := fun i => l i - l (i+1)) (f := e) (g := fun i => q i - q (i+1))
    (fun i _ => mul_nonneg (by norm_num) (en i))
    (fun i hi => (hs' i hi).1) (fun i hi => (hs' i hi).2)
  have hq := sum_nonneg (s := range n) (f := fun i => q i - q (i+1))
    (fun i hi => (hs' i hi).1)
  have hev : ∑ i ∈ range n, e i ≤ 3 / 2 * B := by
    unfold e
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  have q0 : q 0 = 1 := by unfold q; rw [hz, hf]
  have l0 : l 0 = 1 := by unfold l; rw [hz, hf]
  rw [sum_range_sub' l, sum_range_sub' q, q0, l0] at hc
  rw [sum_range_sub' q, q0] at hq
  have cs : (1 - l n)^2 ≤ 3 / 2 * B * (1 - (l n)^2) := by
    have hbound : l n ^ 2 ≤ q n := by
      simpa only [hf, one_mul] using ip_bound f (z n)
    exact hc.trans (mul_le_mul hev (sub_le_sub_left hbound 1) hq (by positivity))
  change 1 - l n ≤ 3 * B / (1 + 3 / 2 * B)
  by_cases hl : 1 - l n ≤ 0
  · exact hl.trans (by positivity)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (lt_of_not_ge hl)
  linarith only [cs]

end CubeWalk
