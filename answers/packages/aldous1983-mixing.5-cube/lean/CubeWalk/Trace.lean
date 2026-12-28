module

public import CubeWalk.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubeWalk

/-- Transfer the comparison gap to even powers of the eigenvalues. See `lem:powers`. -/
theorem powers (x : ℝ) (h : 0 ≤ x) (hu : x ≤ 2 / 3) :
    (1 - 3 / 2 * x) ^ 668 ≤ (1 - x) ^ 1000 := by
  have h1 : 0 ≤ 1-x := by linarith
  have h2 : (1 - 3 / 2 * x) ^ 2 ≤ (1-x)^3 := by
    linarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 3 / 4 - x by linarith)]
  have h3 := pow_le_pow_left₀ (sq_nonneg _) h2 334
  rw [← pow_mul, ← pow_mul] at h3
  exact h3.trans (pow_le_pow_of_le_one h1 (by linarith) (by decide))

private lemma cut (x a b : ℝ) (h : b ≤ a) :
    min x a - min x b ≤ if b < x then a-b else 0 := by
  split
  next h1 => rw [min_eq_right h1.le]; exact sub_le_sub (min_le_right _ _) le_rfl
  next h1 =>
    have h2 := le_of_not_gt h1
    rw [min_eq_left h2, min_eq_left (h2.trans h), sub_self]

/-- Bound a sum by cumulative counts above a decreasing grid. See `thm:grid`. -/
theorem grid {ι : Type} [Fintype ι] (z : ι → ℝ) (t m : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, z i ≤ t 0) (hd : ∀ j < n, t (j+1) ≤ t j)
    (hm : ∀ j < n, (#(univ.filter fun i => t (j+1) < z i) : ℝ) ≤ m j) :
    ∑ i, z i ≤ Fintype.card ι * t n + ∑ j ∈ range n, m j * (t j - t (j+1)) := by
  let A j := ∑ i, min (z i) (t j)
  have hs (j : ℕ) (hj : j ∈ range n) :
      A j - A (j+1) ≤ m j * (t j - t (j+1)) := by
    have lt := mem_range.mp hj
    unfold A
    rw [← sum_sub_distrib]
    apply le_trans (sum_le_sum fun i _ => cut (z i) (t j) (t (j+1)) (hd j lt))
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hm j lt) (sub_nonneg.mpr (hd j lt))
  have he := sum_le_sum hs
  rw [sum_range_sub' A] at he
  have hz : A 0 = ∑ i, z i := sum_congr rfl (fun i _ => min_eq_left (h i))
  have hn : A n ≤ Fintype.card ι * t n := by
    simpa using (sum_le_sum (s := univ) fun i _ => min_le_right (z i) (t n))
  linarith

/-- A trace bound gives total variation below Aldous's threshold. See `thm:threshold`. -/
theorem thresholdTest {ι : Type} [Fintype ι] (p : ι → ℝ)
    (h : (Fintype.card ι : ℝ) * ∑ i, (p i - 1 / Fintype.card ι) ^ 2 ≤ 133 / 1000) :
    (∑ i, |p i - 1 / Fintype.card ι|) / 2 < threshold := by
  let z i := |p i - 1 / Fintype.card ι|
  have hs : (∑ i, z i)^2 ≤ 133 / 1000 := by
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) z
    apply le_trans _ h
    simpa [z] using cs
  unfold threshold
  have upper : (∑ i, z i) < 367 / 1000 := by
    by_contra! hh
    linarith [(sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 367 / 1000)
      (le_trans (by norm_num) hh)).mpr hh]
  apply lt_trans (div_lt_div_of_pos_right upper (by norm_num : (0 : ℝ) < 2))
  rw [lt_div_iff₀ (by positivity : 0 < 2 * Real.exp 1)]
  linarith [Real.exp_one_lt_d9]

end CubeWalk
