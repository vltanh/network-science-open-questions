module

public import TreeDegrees.Defs

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

namespace TreeDegrees

private lemma single (a j : ℕ) :
    (bin a (a + 1)).coeff j ≤ (a + 1 : ℝ) ^ a * (1 / (j.factorial : ℝ)) := by
  rw [bin, coeff_X_add_C_pow]
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  by_cases h : j ≤ a
  · have ht : (j.factorial : ℝ) * a.choose j ≤ (a + 1 : ℝ) ^ j := by
      have hn := Nat.descFactorial_le_pow a j
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hn
      exact (show (j.factorial : ℝ) * a.choose j ≤ (a : ℝ) ^ j by exact_mod_cast hn).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) _)
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hf]
    calc
      _ = (a + 1 : ℝ) ^ (a - j) * ((j.factorial : ℝ) * a.choose j) := by ring
      _ ≤ (a + 1 : ℝ) ^ (a - j) * (a + 1 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel h]
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.cast_zero, mul_zero]
    positivity

private lemma exponential (a : ℕ) :
    ((a + 1 : ℝ) / (a + 2 : ℝ)) ^ a ≤ Real.exp (2 / (a + 2)) * Real.exp (-1) := by
  have h : (a + 1 : ℝ) / (a + 2) ≤ Real.exp (-(1 / (a + 2 : ℝ))) := by
    apply le_trans _ (Real.add_one_le_exp _)
    field_simp
    linarith
  have ht := pow_le_pow_left₀ (by positivity) h a
  rw [← Real.exp_natCast_mul] at ht
  rw [← Real.exp_add, show 2 / (a + 2 : ℝ) + -1 = a * -(1 / (a + 2 : ℝ)) by
    field_simp
    ring]
  exact ht

/-- The benchmark is bounded termwise by a multiple of the Poisson mass. See `lem:poisson`. -/
theorem binomialTail (a k : ℕ) :
    cdf (bin a (a + 1)) k ≤ Real.exp (2 / (a + 2)) * poisson k := by
  let H := ∑ j ∈ range (k + 1), 1 / (j.factorial : ℝ)
  have hp : 0 ≤ H := sum_nonneg fun _ _ => by positivity
  have hc : ∑ j ∈ range (k + 1), (bin a (a + 1)).coeff j ≤ (a + 1 : ℝ) ^ a * H := by
    unfold H
    rw [mul_sum]
    exact sum_le_sum fun j _ => single a j
  have he : (bin a (a + 1)).eval 1 = (a + 2 : ℝ) ^ a := by
    simp only [bin, eval_pow, eval_add, eval_X, eval_C]
    congr 1
    ring
  unfold cdf
  rw [he]
  apply (div_le_div_of_nonneg_right hc (by positivity)).trans
  rw [mul_comm _ H, mul_div_assoc, ← div_pow]
  unfold poisson
  rw [← mul_assoc, mul_comm (Real.exp _ * Real.exp _)]
  exact mul_le_mul_of_nonneg_left (exponential a) hp

end TreeDegrees
