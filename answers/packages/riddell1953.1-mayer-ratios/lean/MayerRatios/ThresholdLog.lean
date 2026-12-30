module

public import MayerRatios.ThresholdLogStrip

@[expose] public section

namespace MayerRatios.Threshold

open MeasureTheory LogCurve

/-- The integral of the logarithm is holomorphic on the slit plane, maps the upper
half-plane into a strip and has derivative given by the Stieltjes kernel. -/
theorem integrated {a : ℝ} {G : ℂ → ℂ} {u D : ℝ → ℝ} (ha : 0 < a) (hc : Arc a G u D) :
    let P := fun z : ℂ =>
      (∫ y in Set.Icc 0 (Real.pi/a), Complex.log (1+z*(D y:ℂ))) / Real.pi
    AnalyticOnNhd ℂ P {z | z.im ≠ 0 ∨ -(D 0)⁻¹ < z.re} ∧
    (∀ z : ℂ, 0 < z.im → 0 < (P z).im ∧ (P z).im < Real.pi/a) ∧
    ∀ x : ℝ, 0 ≤ x → (P x).im = 0 ∧ 0 ≤ (P x).re ∧
      HasDerivAt P (((∫ y in Set.Icc 0 (Real.pi/a), D y / (1+x*D y)) / Real.pi : ℝ) : ℂ) x := by
  refine ⟨analytic_value ha hc,fun _ hz => upper_value ha hc hz,fun _ hx => ?_⟩
  obtain ⟨hi,hr⟩ := real_value ha hc hx
  exact ⟨hi,hr,real_derivative ha hc hx⟩

end MayerRatios.Threshold
