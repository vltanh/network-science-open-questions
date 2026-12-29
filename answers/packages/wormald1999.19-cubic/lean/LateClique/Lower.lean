module

public import LateClique.Clock

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LateClique

variable {V : Type}

open Real Filter

private theorem expBudget (m : ℝ) (hm : 0 < m) (hl : 8 ≤ log m) :
    exp (budget m) = m * (log m)^2 * exp 8 := by
  have hl' : 0 < log m := by linarith
  rw [budget, exp_add, exp_add, exp_log hm, two_mul, exp_add, exp_log hl', sq]

/-- Evaluate the union bound at the prescribed cutoff. See `lem:cutoff`. -/
theorem cutoff (m : ℝ) (hm : 0 < m) (hl : 8 ≤ Real.log m) :
    m * miss (budget m) ≤ 1/8 := by
  have hl' : 0 < log m := by linarith
  have hu : budget m ≤ 4 * log m := by
    unfold budget
    linarith [log_le_sub_one_of_pos hl']
  have hb : 0 ≤ budget m := by
    unfold budget
    linarith [log_nonneg (show 1 ≤ log m by linarith)]
  have he : (128 : ℝ) ≤ exp 8 := by
    have h := Real.pow_div_factorial_le_exp 8 (by norm_num) 5
    norm_num [Nat.factorial] at h
    linarith
  have hp : 8 * (1 + budget m + budget m ^ 2 / 2) ≤ (log m)^2 * exp 8 := by
    have hh := mul_le_mul_of_nonneg_left he (sq_nonneg (log m))
    nlinarith [pow_le_pow_left₀ hb hu 2, sq_nonneg (log m - 8)]
  rw [miss, ← mul_div_assoc, div_le_div_iff₀ (exp_pos _) (by norm_num), expBudget m hm hl]
  linarith [mul_le_mul_of_nonneg_left hp hm.le]

/-- Convert the reservation probability to an inverse logarithm bound. See `lem:lower`. -/
theorem lower (m T : ℝ) (hm : 0 < m) (hl : 8 ≤ Real.log m) :
    1/(64 * Real.exp (32 + 18*T)) ≤ reserve m T * (Real.log m)^8 := by
  have h := cutoff m hm hl
  have hl' : 0 < log m := by linarith
  have he : exp (4 * budget m + 18 * T) = m^4 * (log m)^8 * exp (32 + 18*T) := by
    have he4 (x : ℝ) : exp (4 * x) = exp x ^ 4 := by
      simpa using Real.exp_natCast_mul 4 x
    rw [exp_add, he4, expBudget m hm hl, exp_add 32, show (32:ℝ) = 4*8 by norm_num, he4]
    ring
  rw [reserve, exp_neg, he]
  field_simp
  linarith

/-- Any probabilities satisfying the eventual reservation bound violate the proposed scale. See `thm:separation`. -/
theorem separation (m p : ℕ → ℝ) (T : ℝ)
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hp : ∀ᶠ n in Filter.atTop, reserve (m n) T ≤ p n) :
    Filter.Tendsto (fun n => (m n + 4)^2 * p n) Filter.atTop Filter.atTop := by
  let C := 1/(64 * exp (32 + 18*T))
  have hC : 0 < C := by unfold C; positivity
  have hlog := Real.tendsto_log_atTop.comp hm
  have ht : Tendsto (fun n => C / 362880 * log (m n)) atTop atTop :=
    hlog.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [hm.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop 8), hp] with n h1 hl hd
  change (8:ℝ) ≤ log (m n) at hl
  have h2 : 0 < m n := by linarith
  have h3 : 0 < log (m n) := by linarith
  have h4 : C ≤ p n * (log (m n))^8 :=
    (lower (m n) T h2 hl).trans (mul_le_mul_of_nonneg_right hd (by positivity))
  have h5 : 0 ≤ p n := nonneg_of_mul_nonneg_left (hC.le.trans h4) (by positivity)
  have he := Real.pow_div_factorial_le_exp _ h3.le 9
  rw [exp_log h2] at he
  norm_num [Nat.factorial] at he
  calc
    _ ≤ p n * (log (m n))^8 / 362880 * log (m n) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 (by norm_num)) h3.le
    _ = ((log (m n))^9 / 362880) * p n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (m n)]) h5

end LateClique
