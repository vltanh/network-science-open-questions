module

public import CutFactors.Profile

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutFactors

variable {V : Type} [Fintype V]

variable {I J : Type} [Fintype I] [Fintype J]

private theorem cut_mass (p : I → ℕ) (i : I) (a t : ℕ) :
    mass p t + layer (p i - a) t = mass (cut p i a) t + layer (p i) t := by
  have e : ∑ x, (layer (p x) t + if x = i then layer (p i - a) t else 0) =
      ∑ x, (layer (cut p i a x) t + if x = i then layer (p i) t else 0) := by
    refine sum_congr rfl fun x _ => ?_
    by_cases h : x = i <;> simp [cut, h, add_comm]
  simpa [mass, sum_add_distrib] using e

private def loss (a d t : ℕ) : ℕ := if d < t + 2 ∧ t + 2 ≤ a then d else 0

private theorem loss_le (a d N : ℕ) :
    2 * ∑ t ∈ range N, loss a d t ≤ pair a := by
  have h : (range N).filter (fun t => d < t + 2 ∧ t + 2 ≤ a) ⊆ Ico (d - 1) (a - 1) := by
    intro t ht
    simp only [mem_filter, mem_range] at ht
    rw [mem_Ico]
    omega
  have b := card_le_card h
  rw [Nat.card_Ico] at b
  simp only [loss, ← sum_filter, sum_const, smul_eq_mul, pair]
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right d b)).trans
  by_cases hd : d = 0
  · simp [hd]
  by_cases ha : d < a
  · rw [show a - 1 - (d - 1) = a - d by omega]
    have h1 : 1 ≤ d := by omega
    have h2 : 1 ≤ a - d := by omega
    have h3 : a = d + (a - d) := by omega
    have h4 : a - 1 + 1 = a := by omega
    nlinarith [Nat.mul_le_mul_left d h1, Nat.mul_le_mul_left (a-d) h2,
      congrArg (fun x => x * x) h3, congrArg (fun x => a * x) h4]
  · simp [show a - 1 - (d - 1) = 0 by omega]

private theorem min_step (p : I → ℕ) (q : J → ℕ) (i : I) (j : J)
    (hi : ∀ x, p x ≤ p i) (hij : p i ≤ q j) (t : ℕ) :
    min (mass p t) (mass q t) ≤ layer (p i) t + loss (p i) (q j - p i) t +
      min (mass (cut p i (p i)) t) (mass (cut q j (p i)) t) := by
  by_cases h : t + 2 ≤ p i
  · have hp := cut_mass p i (p i) t
    have hq := cut_mass q j (p i) t
    simp only [layer, loss, ite_eq_left h, ite_eq_left (h.trans hij), Nat.sub_self,
      show ¬t+2 ≤ 0 by omega, ite_false] at hp hq ⊢
    by_cases hb : t + 2 ≤ q j - p i
    · rw [ite_eq_left hb] at hq
      omega
    · rw [ite_eq_right hb] at hq
      rw [ite_eq_left ⟨by omega, h⟩]
      omega
  · have e : mass p t = 0 := sum_eq_zero fun i' _ => by
      have := hi i'
      exact ite_eq_right (by omega)
    omega

/-- At a greedy step the profile drops by at most three halves of the new ordered-pair count. See `lem:step`. -/
theorem profile_step {I J : Type} [Fintype I] [Fintype J]
    (N : ℕ) (p : I → ℕ) (q : J → ℕ) (i : I) (j : J)
    (hi : ∀ x, p x ≤ p i) (hij : p i ≤ q j) :
    2 * profile N p q ≤ 3 * pair (p i) +
      2 * profile N (cut p i (p i)) (cut q j (p i)) := by
  have b := sum_le_sum (s := range N) fun t _ => min_step p q i j hi hij t
  rw [sum_add_distrib, sum_add_distrib, layer_sum] at b
  have m := Nat.mul_le_mul_right (p i) (min_le_right N (p i - 1))
  rw [mul_comm (p i - 1)] at m
  have e := loss_le (p i) (q j - p i) N
  unfold pair at e
  unfold pair profile
  omega

end CutFactors
