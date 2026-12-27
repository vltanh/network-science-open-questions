module

public import ShiftGap.Length

@[expose] public section
open MeasureTheory
open scoped Classical
noncomputable section

namespace ShiftGap

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem slope (x y c : ℝ) (hc : 0 ≤ c) :
    c * |x-y| ≤ kernel c x y + kernel 0 x y := by
  have e : (x+c)^2-(y+c)^2 - ((x+0)^2-(y+0)^2) = 2*c*(x-y) := by ring
  have t := abs_sub ((x+c)^2-(y+c)^2) ((x+0)^2-(y+0)^2)
  rw [e, abs_mul, abs_of_nonneg (show 0 ≤ 2*c by positivity)] at t
  unfold kernel
  linarith only [t]

/-- A common bound on the shifts dominates the mean absolute difference. See `lem:infinity`. -/
theorem at_infinity {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Normalized μ)
    {u : ℝ} (b : Bounds μ u) : spread μ ≤ u := by
  by_contra! hlt
  have hu := b.1
  let c := (2*u+1)/(spread μ-u)
  have pos : 0 < c := div_pos (by positivity) (sub_pos.mpr hlt)
  have high : radius c ≤ c + 1 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [rad_sq]
    nlinarith
  have a := integral_mono ((int_spread h).const_mul c)
    ((int_kernel h c).fun_add (int_kernel h 0)) (fun z => slope z.1 z.2 c pos.le)
  rw [integral_const_mul, integral_add (int_kernel h c) (int_kernel h 0)] at a
  change c * spread μ ≤ cost μ c + cost μ 0 at a
  have e : c * (spread μ-u) = 2*u+1 := div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
  have r0 : radius 0 = 1 := by simp [radius]
  have z := b.2 0
  rw [r0] at z
  linarith only [a, e, z, b.2 c, mul_le_mul_of_nonneg_left high hu]

/-- A cubic necessary condition for any simultaneous bound. See `thm:cubic`. -/
theorem cubic {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Normalized μ)
    {u : ℝ} (b : Bounds μ u) : 1 ≤ u^2 * (1 + u) := by
  have t : 1 ≤ u * lengthMean μ := by
    unfold lengthMean
    rw [← integral_const_mul]
    refine le_trans (random_shift h) (integral_mono (int_anchor h) ((int_radius h).const_mul _) ?_)
    intro x
    simpa only [rad_neg] using b.2 (-x)
  have e := (length_spread h).trans (add_le_add_right (at_infinity h b) 1)
  calc
    (1:ℝ) ≤ (u * lengthMean μ)^2 := by nlinarith only [t]
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left e (sq_nonneg _)

end ShiftGap
