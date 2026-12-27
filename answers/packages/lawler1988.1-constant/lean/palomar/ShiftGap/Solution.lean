module

public import ShiftGap.Triangle

public section
open MeasureTheory
open ShiftGap
open scoped Classical

namespace ShiftGapChallenge

theorem line_three (x y z : ℝ) :
    ((x-y)^2 + (y-z)^2 + (z-x)^2) / 2 ≤
      kernel (-x) y z + kernel (-y) x z + kernel (-z) x y := by
  exact ShiftGap.line_three x y z

theorem random_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Normalized μ) :
    1 ≤ ∫ x, cost μ (-x) ∂μ := by
  exact ShiftGap.random_shift h

theorem chord (x y : ℝ) :
    radius x * radius y ≤ |x-y| +
      ((1 + x*y)^2 / (1 + x^2) + (1 + x*y)^2 / (1 + y^2)) / 2 := by
  exact ShiftGap.chord x y

theorem length_spread {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Normalized μ) :
    lengthMean μ ^ 2 ≤ 1 + spread μ := by
  exact ShiftGap.length_spread h

theorem at_infinity {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Normalized μ)
    {u : ℝ} (b : Bounds μ u) : spread μ ≤ u := by
  exact ShiftGap.at_infinity h b

theorem cubic {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Normalized μ)
    {u : ℝ} (b : Bounds μ u) : 1 ≤ u^2 * (1 + u) := by
  exact ShiftGap.cubic h b

theorem witness_formula (c : ℝ) :
    cost witness c = max (4/5 + Real.sqrt 5 / 25 * |c|) (9 * Real.sqrt 5 / 25 * |c|) := by
  exact ShiftGap.witness_formula c

theorem sharp_witness :
    IsProbabilityMeasure witness ∧ Normalized witness ∧
      Bounds witness (9 * Real.sqrt 5 / 25) ∧
      ∀ u : ℝ, Bounds witness u → 9 * Real.sqrt 5 / 25 ≤ u := by
  exact ShiftGap.sharp_witness

theorem interval {r : ℝ} (hr : 0 ≤ r) (hc : r^2 * (1 + r) ≤ 1) :
    4 * r^2 ≤ kappa ∧ kappa ≤ 324/125 := by
  exact ShiftGap.interval hr hc

theorem area_bound (a b c D : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ D) (sum : a+b+c = 1) (prod : a*b*c = D^2)
    (circ : a*b+b*c+c*a = D^2 + 2*(9 * Real.sqrt 5 / 25)*D) :
    D ≤ 2 * Real.sqrt 5 / 25 ∧
    0 ≤ 1 - (a*b+b*c+c*a) - D^2 - (9 * Real.sqrt 5 / 25)^2 := by
  exact ShiftGap.area_bound a b c D ha hb hc hd sum prod circ

end ShiftGapChallenge
