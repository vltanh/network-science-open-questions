module

public import ReceiverTest.Calibration
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace ReceiverTest

private theorem weight (d : ℝ) (hd : 0 < d) (k : ℕ) : 0 ≤ prob d k := by
  unfold prob
  positivity

private theorem law (d : ℝ) : HasSum (fun k => prob d k) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp d).mul_left (Real.exp (-d)) using 1
  · simp only [prob, mul_div_assoc]
  · simp [← Real.exp_eq_exp_ℝ, ← Real.exp_add]

private theorem bias {d z : ℝ} (f : ℝ → ℝ)
    (h : HasSum (fun k : ℕ => prob d k * f (k+1)) z) :
    HasSum (fun k : ℕ => prob d k * (k * f k)) (d*z) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Nat.cast_zero, zero_mul, mul_zero, sub_zero, Nat.cast_add,
    Nat.cast_one]
  refine (h.mul_left d).congr_fun fun k => ?_
  unfold prob
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have ha : (0 : ℝ) < Nat.factorial k := by positivity
  field_simp

private theorem expectation (d : ℝ) : HasSum (fun k : ℕ => prob d k * k) d := by
  simpa using (bias (d := d) (z := 1) (fun _ => 1) (by simpa using law d))

private theorem logWeight (d : ℝ) (hd : 0 < d) :
    Summable (fun k : ℕ => prob d k * Real.log (k+1)) := by
  apply Summable.of_nonneg_of_le _ _ (expectation d).summable
  · exact fun k => mul_nonneg (weight d hd k) (Real.log_nonneg (by simp))
  · intro k
    exact mul_le_mul_of_nonneg_left (by
      simpa using Real.log_le_sub_one_of_pos (show (0:ℝ) < k+1 by positivity)) (weight d hd k)

/-- Poisson size bias gives an absolutely convergent representation of the
mean deviance. See `thm:poisson-mean`. -/
theorem poissonMean (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k) 1 ∧
    HasSum (fun k : ℕ => prob d k * D d k) (phi d) ∧
    Summable (fun k : ℕ => prob d k * Real.log (k+1)) ∧
    phi d = 2*d*((∑' k : ℕ, prob d k * Real.log (k+1)) - Real.log d) := by
  let z := ∑' k : ℕ, prob d k * Real.log (k+1)
  have hz : HasSum (fun k : ℕ => prob d k * Real.log (k+1)) z := (logWeight d hd).hasSum
  have h : HasSum (fun k : ℕ => prob d k * D d k) (2*d*(z - Real.log d)) := by
    have h1 := bias Real.log hz
    have h2 := expectation d
    have h3 := law d
    have h4 := (((h1.sub (h2.mul_right (Real.log d))).sub h2).add (h3.mul_right d)).mul_left 2
    rw [show 2*d*(z-Real.log d) = 2 * (d*z-d*Real.log d-d+1*d) by ring]
    refine h4.congr_fun fun k => ?_
    unfold D
    by_cases hk : k = 0
    · simp [hk]; ring
    rw [Real.log_div (by exact_mod_cast hk) hd.ne']
    ring
  exact ⟨law d, h.summable.hasSum, hz.summable, h.tsum_eq⟩

private theorem logRatio : Real.log (20/9) < 799/1000 := by
  rw [show (20:ℝ)/9 = (2^2 * 5)/3^2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9, Real.log_three_gt_d9]

private theorem exponential : 606/1000 < Real.exp (-(1/2)) := by
  have h := Real.exp_neg_one_gt_d9
  rw [show (-1:ℝ) = -(1/2) + -(1/2) by ring, Real.exp_add] at h
  nlinarith [Real.exp_pos (-(1/2))]

/-- The actual Poisson mean is below one at 9/20 and above one at 1/2. See `thm:poisson-ends`. -/
theorem poissonEndpoints : phi (9/20) < 1 ∧ 1 < phi (1/2) := by
  apply endpoints
  · rw [(poissonMean (9/20) (by norm_num)).2.2.2]
    have h (d : ℝ) (hd : 0 < d) :
        (∑' k : ℕ, prob d k * Real.log (k + 1)) ≤ d * Real.log 2 := by
      have upper := (expectation d).mul_right (Real.log 2)
      rw [← upper.tsum_eq]
      apply (logWeight d hd).tsum_le_tsum _ upper.summable
      intro k
      have h : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
      rw [mul_assoc, ← Real.log_pow]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) h) (weight d hd k)
    have h1 : -Real.log (9/20) = Real.log (20/9) := by
      rw [← Real.log_inv]; norm_num
    linarith [h (9/20) (by norm_num), logRatio, Real.log_two_lt_d9]
  · rw [(poissonMean (1/2) (by norm_num)).2.2.2]
    have lb := (logWeight (1/2) (by norm_num)).sum_le_tsum (range 4)
      fun k _ => mul_nonneg (weight (1/2) (by norm_num) k) (Real.log_nonneg (by simp))
    norm_num [sum_range_succ, prob, Nat.factorial, Real.log_four_eq] at lb
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    have h2 : 693/1000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h3 : 109/100 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
    unfold prob
    have hp := Real.exp_pos (-(1/2))
    linarith [mul_le_mul_of_nonneg_left h2 hp.le, mul_le_mul_of_nonneg_left h3 hp.le,
      exponential]
private theorem squareBound (d : ℝ) (hl : 9/20 ≤ d) (hu : d ≤ 1/2) (k : ℕ) :
    (D d k - 1)^2 ≤ 4/9 + ((k:ℝ) * (k-1))^2 := by
  have hd : 0 < d := by linarith
  have lo : Real.log (1/d) ≥ Real.log 2 + 1 - 2*d := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 2*d by positivity)
    rw [Real.log_mul (by norm_num) hd.ne'] at h
    rw [Real.log_div one_ne_zero hd.ne', Real.log_one]
    linarith
  have hi : Real.log (1/d) ≤ 799/1000 := by
    refine le_trans (Real.log_le_log (by positivity) ?_) logRatio.le
    rw [div_le_iff₀ hd]
    linarith
  rcases k with _|_|k
  · norm_num [D]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  · norm_num [D]
    have l : 1/3 ≤ 2*(Real.log d * (-1) - 1 + d) := by
      rw [Real.log_div one_ne_zero hd.ne', Real.log_one] at lo
      linarith [Real.log_two_gt_d9]
    have u : 2*(Real.log d * (-1) - 1 + d) ≤ 5/3 := by
      rw [Real.log_div one_ne_zero hd.ne', Real.log_one] at hi
      linarith
    nlinarith
  · let y : ℝ := ↑(k+2)
    have hy : 2 ≤ y := by unfold y; push_cast; linarith [(Nat.cast_nonneg (α := ℝ) k)]
    have py : 0 < y := by linarith
    have logr : Real.log (2/d) ≤ 3/2 := by
      rw [show 2/d = 2*(1/d) by ring, Real.log_mul (by norm_num) (by positivity)]
      linarith [Real.log_two_lt_d9]
    have l : 0 ≤ D d y := by
      have h := Real.log_le_sub_one_of_pos (div_pos hd py)
      rw [Real.log_div hd.ne' py.ne'] at h
      have h1 := mul_le_mul_of_nonneg_left h py.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ py.ne'] at h1
      unfold D
      rw [Real.log_div py.ne' hd.ne']
      linarith
    have h : |D d y - 1| ≤ y*(y-1) := by
      rw [abs_le]
      exact ⟨by nlinarith, tangent d y hd hu hy logr⟩
    have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h1
    change (D d y - 1)^2 ≤ 4/9 + (y*(y-1))^2
    linarith

private theorem factorials (d : ℝ) :
    HasSum (fun k : ℕ => prob d k * (4/9 + ((k:ℝ) * (k-1))^2))
      (4/9 + d^4+4*d^3+2*d^2) := by
  have h2 : HasSum (fun k : ℕ => prob d k * (k * (k-1))) (d^2) := by
    rw [sq]
    exact bias (fun t => t-1) (by simpa using expectation d)
  have h3 : HasSum (fun k : ℕ => prob d k * (k * ((k-1) * (k-2)))) (d^3) := by
    rw [show d^3=d*d^2 by ring]
    apply bias (fun t => (t-1)*(t-2))
    exact h2.congr_fun fun k => by ring
  have h4 : HasSum (fun k : ℕ => prob d k * (k * ((k-1) * ((k-2) * (k-3))))) (d^4) := by
    rw [show d^4=d*d^3 by ring]
    apply bias (fun t => (t-1)*((t-2)*(t-3)))
    exact h3.congr_fun fun k => by ring
  have h0 : HasSum (fun k => prob d k * (4/9)) (4/9) := by
    simpa using (law d).mul_right (4/9)
  refine (((h0.add h4).add (h3.mul_left 4)).add (h2.mul_left 2)).congr_fun fun k => ?_
  rw [deviation]
  ring

/-- The deviance variance of a Poisson count stays strictly below two on the
whole interval containing the exceptional mean. See `thm:poisson-variance`. -/
theorem poissonMismatch (d : ℝ) (hl : 9/20 ≤ d) (hu : d ≤ 1/2) :
    Summable (fun k : ℕ => prob d k * (D d k - 1)^2) ∧
    Summable (fun k : ℕ => prob d k * (D d k - phi d)^2) ∧
    (∑' k : ℕ, prob d k * (D d k - phi d)^2) ≤
      (∑' k : ℕ, prob d k * (D d k - 1)^2) ∧
    (∑' k : ℕ, prob d k * (D d k - 1)^2) < 2 := by
  have hd : 0 < d := by linarith
  have h := factorials d
  have bound (k : ℕ) := mul_le_mul_of_nonneg_left (squareBound d hl hu k) (weight d hd k)
  have sm : Summable (fun k : ℕ => prob d k * (D d k - 1)^2) :=
    Summable.of_nonneg_of_le (fun k => mul_nonneg (weight d hd k) (sq_nonneg _))
      bound h.summable
  have h1 := ((poissonMean d hd).2.1).mul_right (2*(phi d-1))
  have h2 := (law d).mul_right ((phi d)^2-1)
  have hs : HasSum (fun k : ℕ => prob d k * (D d k - phi d)^2)
      ((∑' k : ℕ, prob d k * (D d k - 1)^2) - (phi d-1)^2) := by
    rw [show (phi d-1)^2 = phi d*(2*(phi d-1))-1*((phi d)^2-1) by ring]
    exact (sm.hasSum.sub (h1.sub h2)).congr_fun fun k => by ring
  refine ⟨sm, hs.summable, ?_, mismatch d _ hd.le hu ?_⟩
  · rw [hs.tsum_eq]
    exact sub_le_self _ (sq_nonneg _)
  · exact (sm.tsum_le_tsum bound h.summable).trans_eq h.tsum_eq

end ReceiverTest
