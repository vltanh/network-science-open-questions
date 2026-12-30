module

public import PerfectMark.Residue

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PerfectMark



/-- The single and shared exponents combine to the correction for even cycles. See `lem:hazard`. -/
theorem hazard (r : ℝ) :
    (r+1)*r * r/2 - (((r+1)*r)/2)^2 = -(r+1)*(r-1)*r^2/4 := by
  ring

/-- The Poisson second moment series sums to the shared path prediction. See `thm:series`. -/
theorem secondMoment (r : ℝ) (hr : 1 < r) :
    HasSum (fun k : ℕ => r^(k+1) / (2*(k+1 : ℝ)) * (shift r (k+1))^2)
      (-r^2/2 * Real.log (1-1/r) - (r+1)*(r-1)*r^2/4 * Real.log (1-1/r^2)) := by
  have hr₀ : 0 < r := by linarith
  have h : |1/r| < 1 := by rw [abs_of_pos (by positivity), div_lt_iff₀ hr₀]; linarith
  have h' : |(-1)/r| < 1 := by simpa only [neg_div,abs_neg] using h
  have hu : 0 < 1-1/r := by linarith [le_abs_self (1/r)]
  have hv : 0 < 1-(-1)/r := by linarith [le_abs_self ((-1)/r)]
  let C := (r+1)*(r-1)*r^2/4
  have he : -r^2/2 * Real.log (1-1/r) - C * Real.log (1-1/r^2) =
      (r^2/2+C)*(-Real.log (1-1/r)) + C*(-Real.log (1-(-1)/r)) := by
    rw [show 1-1/r^2 = (1-1/r)*(1-(-1)/r) by field_simp; ring,
      Real.log_mul hu.ne' hv.ne']
    ring
  rw [he]
  apply (((Real.hasSum_pow_div_log_of_abs_lt_one h).mul_left (r^2/2+C)).add
    ((Real.hasSum_pow_div_log_of_abs_lt_one h').mul_left C)).congr_fun
  intro k
  have he' : ((-1 : ℝ)^(k+1))^2 = 1 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  simp only [shift,C, div_pow,one_pow]
  have hpow : 0 < r^(k+1) := by positivity
  field_simp
  linear_combination 4*(r-1)^2 * he'

end PerfectMark
