module

public import MayerRatios.SwitchDefs
public import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b : ℝ} {w : ℂ}

/-- A simple imaginary root extends to a differentiable branch, with the displayed
velocity and local uniqueness. -/
theorem localBranch (he : W y b w = 0) (hd : deriv (W y b) w ≠ 0) :
    ∃ f : ℝ → ℂ, f b = w ∧ HasDerivAt f (-tangent y w / deriv (W y b) w) b ∧
      (∀ᶠ r in 𝓝 b, W y r (f r) = 0) ∧
      (∀ᶠ u : ℝ × ℂ in 𝓝 (b,w), W y u.1 u.2 = 0 → f u.1 = u.2) := by sorry

end
end MayerRatios.Switch
