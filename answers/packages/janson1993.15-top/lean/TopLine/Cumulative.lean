module

public import TopLine.Failure

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TopLine


/-- Summed cost along steps gaining exactly one vertex. See `lem:harmonic`. -/
theorem harmonic (v : ℕ → ℕ) (R N n : ℕ) (hr : 1 ≤ R) (h : Monotone v)
    (hlo : ∀ i ∈ Ico R N, 1 ≤ v i) (hhi : ∀ i ∈ Ico R N, v i ≤ n) :
    (∑ i ∈ (Ico R N).filter (fun i => v (i+1) = v i+1),
      1/((i:ℝ)*v i)) ≤ (∑ j ∈ Icc 1 n, 1/(j:ℝ)) / R := by
  let t := (Ico R N).filter (fun i => v (i+1) = v i+1)
  have inc (i j : ℕ) (hi : i ∈ t) (hij : i < j) : v i < v j := by
    have hs := (mem_filter.mp hi).2
    have h' := h (show i+1 ≤ j by omega)
    omega
  have inj : Set.InjOn v ↑t := by
    intro i hi j hj he
    rcases lt_trichotomy i j with lt | eq | gt
    · exact False.elim ((inc i j hi lt).ne he)
    · exact eq
    · exact False.elim ((inc j i hj gt).ne he.symm)
  have sub : t.image v ⊆ Icc 1 n := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hs := (mem_filter.mp hi).1
    exact mem_Icc.mpr ⟨hlo i hs, hhi i hs⟩
  have R0 : (0:ℝ) < R := by exact_mod_cast hr
  apply (le_div_iff₀ R0).mpr
  calc
    _ ≤ ∑ i ∈ t, 1/(v i:ℝ) := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have hv := (mem_filter.mp hi).1
      have hh := (mem_Ico.mp hv).1
      have h' : (R:ℝ) ≤ i := by exact_mod_cast hh
      have iv : (0:ℝ) < v i := by exact_mod_cast hlo i hv
      have ii : (0:ℝ) < i := R0.trans_le h'
      field_simp
      exact h'
    _ = ∑ j ∈ t.image v, 1/(j:ℝ) := (sum_image (f := fun j : ℕ => 1/(j:ℝ)) inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)

/-- Absolute errors in lost mass are controlled by the local errors. See `thm:accumulated`. -/
theorem accumulated (s p f a : ℕ → ℝ) (n : ℕ) (h : s 0 = p 0)
    (hs : ∀ i, s (i+1) = s i - f i)
    (hp : ∀ i, p (i+1) = (1-a i)*p i)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    |s n-p n| + (∑ i ∈ range n, |f i - a i*p i|) ≤
      2 * ∑ i ∈ range n, |f i - a i*s i| := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    have step : |s (n+1)-p (n+1)| ≤ (1-a n)*|s n-p n| + |f n-a n*s n| := by
      rw [hs, hp, show s n - f n - (1-a n)*p n =
        (1-a n)*(s n-p n) - (f n-a n*s n) by ring]
      exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (ha n).2)])
    have cost : |f n-a n*p n| ≤ |f n-a n*s n| + a n*|s n-p n| := by
      apply (abs_sub_le _ (a n*s n) _).trans
      rw [← mul_sub, abs_mul, abs_of_nonneg (ha n).1]
    rw [sum_range_succ, sum_range_succ]
    linarith

/-- A bound on the normalized error across an interval of excesses. See `lem:normalized`. -/
theorem normalized (s p f a : ℕ → ℝ) (c : ℝ) (l n : ℕ) (hl : l ≤ n)
    (hc : 0 < c) (hs : ∀ i, s (i+1) = s i - f i)
    (hp : ∀ i, p (i+1) = (1-a i)*p i) (hb : ∀ i, c ≤ p i) :
    c * |s n/p n - s l/p l| ≤ ∑ i ∈ Ico l n, |f i - a i*s i| := by
  induction n, hl using Nat.le_induction with
  | base => simp
  | succ n hl ih =>
    have hn : 0 < p n := hc.trans_le (hb n)
    have hn' : 0 < p (n+1) := hc.trans_le (hb _)
    have hd : s (n+1)/p (n+1) - s n/p n = -(f n - a n*s n)/p (n+1) := by
      field_simp
      rw [hs, hp]
      ring
    have h1 : c * |s (n+1)/p (n+1) - s n/p n| ≤ |f n-a n*s n| := by
      rw [hd, abs_div, abs_neg, abs_of_pos hn', ← mul_div_assoc]
      apply (div_le_iff₀ hn').mpr
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left
      (abs_sub_le (s (n+1)/p (n+1)) (s n/p n) (s l/p l)) hc.le
    rw [sum_Ico_succ_top hl]
    linarith

end TopLine
