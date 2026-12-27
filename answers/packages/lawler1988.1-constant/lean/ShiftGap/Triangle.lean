module

public import ShiftGap.Interval

@[expose] public section
open MeasureTheory
open scoped Classical
noncomputable section

namespace ShiftGap

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem large_root (a b c : ℝ) (sum : a+b+c = 1) :
    ∃ t : ℝ, 1/3 ≤ t ∧ (t-a)*(t-b)*(t-c) = 0 := by
  by_cases x : 1/3 ≤ a
  · exact ⟨a, x, by ring⟩
  by_cases y : 1/3 ≤ b
  · exact ⟨b, y, by ring⟩
  exact ⟨c, by linarith, by ring⟩

/-- The area constraint at the critical circumradius. See `lem:area`. -/
theorem area_bound (a b c D : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ D) (sum : a+b+c = 1) (prod : a*b*c = D^2)
    (circ : a*b+b*c+c*a = D^2 + 2*(9 * Real.sqrt 5 / 25)*D) :
    D ≤ 2 * Real.sqrt 5 / 25 ∧
    0 ≤ 1 - (a*b+b*c+c*a) - D^2 - (9 * Real.sqrt 5 / 25)^2 := by
  have d : D ≤ 1/2 := by
    have ab : a*b ≤ 1/4 := by
      nlinarith [sq_nonneg (a-b), mul_nonneg hc (show 0 ≤ 1+a+b by positivity)]
    nlinarith only [hd, prod, mul_le_mul_of_nonneg_right ab hc, sum, ha, hb]
  have sr : 2 < Real.sqrt 5 := by nlinarith [root_five, Real.sqrt_nonneg 5]
  have cap : D ≤ 2 * Real.sqrt 5 / 25 := by
    by_contra! high
    obtain ⟨t,ht,root⟩ := large_root a b c sum
    have f : 0 = t^3-t^2+(D^2+2*(9*Real.sqrt 5/25)*D)*t-D^2 := by
      rw [← circ, ← prod]
      linear_combination -root - t^2 * sum
    have lb := mul_nonneg (show 0 ≤ t-1/5 by linarith only [ht]) (sq_nonneg (t-2/5))
    have hp : 0 < (2*(9*Real.sqrt 5/25) + D + 2*Real.sqrt 5/25)*t -
        (D + 2*Real.sqrt 5/25) := by
      have nn : 0 ≤ 2*(9*Real.sqrt 5/25) + D + 2*Real.sqrt 5/25 := by positivity
      linarith only [sr, d, mul_le_mul_of_nonneg_left ht nn]
    have diff := mul_pos (sub_pos.mpr high) hp
    have eq : (Real.sqrt 5)^2 * t = 5*t := by rw [root_five]
    linarith only [f, lb, diff, root_five, eq]
  refine ⟨cap, ?_⟩
  rw [circ]
  have d2 := pow_le_pow_left₀ hd cap 2
  have cd := mul_le_mul_of_nonneg_left cap (show 0 ≤ 2*(9*Real.sqrt 5/25) by positivity)
  linarith only [d2, cd, root_five]

end ShiftGap
