module

public import ReceiverTest.LogSeries

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

lemma prob_tail (d : ℝ) (hd : 0 < d) (m : ℕ) :
    HasSum (fun k => prob d (k+m)) (1 - ∑ k ∈ range m, prob d k) :=
  (hasSum_nat_add_iff' m).mpr (poissonMean d hd).1

lemma shifted_prob (d : ℝ) (k : ℕ) :
    d^2 * prob d k = prob d (k+2) * ((k:ℝ)+1)*(k+2) := by
  have hs := prob_step d (k+1)
  push_cast at hs
  rw [add_assoc (k:ℝ),one_add_one_eq_two] at hs
  rw [mul_right_comm (prob d (k+2)),hs,mul_assoc,prob_step]
  ring

private lemma trap_shift (d : ℝ) (k : ℕ) :
    d^2 * prob d k * trapError k =
      d*prob d (k+1) - prob d (k+2)/2 - d^2 * (prob d k * logStep k) := by
  have hs := prob_step d (k+1)
  push_cast at hs
  rw [add_assoc (k:ℝ),one_add_one_eq_two] at hs
  rw [trapError,← mul_assoc (d^2),shifted_prob,← hs]
  field_simp
  ring

lemma trap_series (d : ℝ) (hd : 0 < d) :
    HasSum (fun k => d^2 * prob d k * trapError k)
      ((prob d 0 - prob d 1)/2 - d^2*deriv meanGap d) := by
  have h := (((prob_tail d hd 1).mul_left d).sub
    ((prob_tail d hd 2).mul_right (1/2))).sub ((logMean_deriv d hd).2.mul_left (d^2))
  simp only [sum_range_succ,sum_range_zero,zero_add] at h
  have he : prob d 1 = d*prob d 0 := by simpa using prob_step d 0
  rw [show (prob d 0 - prob d 1)/2 - d^2*deriv meanGap d =
    d*(1-prob d 0) - (1-(prob d 0+prob d 1))*(1/2) - d^2*deriv logMean d by
      rw [(gap_deriv d hd).deriv,he]; field_simp; ring]
  exact h.congr_fun fun k => by rw [trap_shift]; ring

private lemma scaled_series (d : ℝ) (hd : 0 < d) :
    HasSum (fun k => d^(k+2)/(k.factorial:ℝ)*trapError k)
      ((1-d)/2 - d^2*Real.exp d*deriv meanGap d) := by
  have h := (trap_series d hd).mul_left (Real.exp d)
  have he (k : ℕ) : Real.exp d * prob d k = d^k / k.factorial := by
    rw [prob,← mul_div_assoc,← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  rw [show (1-d)/2 - d^2*Real.exp d*deriv meanGap d =
      Real.exp d*((prob d 0 - prob d 1)/2 - d^2*deriv meanGap d) by
    rw [mul_sub,← mul_div_assoc,mul_sub,he,he]
    norm_num
    ring]
  refine h.congr_fun fun k => ?_
  rw [← mul_assoc (Real.exp d),mul_left_comm (Real.exp d),he,pow_add]
  ring

/-- The weighted derivative of the normalized discrepancy is strictly decreasing.
See `lem:unique`. -/
theorem poissonSlope :
    DifferentiableOn ℝ phi (Set.Ioi 0) ∧
    StrictAntiOn (fun d => d^2 * Real.exp d * deriv (fun t => (phi t - 1)/(2*t)) d)
      (Set.Ioi 0) := by
  constructor
  · intro d hd
    exact (phi_deriv d hd).differentiableAt.differentiableWithinAt
  intro x hx y hy hxy
  have h := hasSum_le (fun k => mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Set.mem_Ioi.mp hx).le hxy.le (k+2))
      (Nat.cast_nonneg k.factorial)) (trap_nonneg k)) (scaled_series x hx) (scaled_series y hy)
  change y^2 * Real.exp y * deriv meanGap y < x^2 * Real.exp x * deriv meanGap x
  linarith only [h,hxy]

end ReceiverTest
