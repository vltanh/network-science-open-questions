module

public import MayerRatios.CutDefs

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

/-- At a negative real activity the strip selects a point of the boundary curve. -/
theorem negative (hc : CurveData κ u) (hy : 0 < s.im) (hp : s.im < Real.pi) :
    (∃ x : ℝ, x < 0 ∧ κ.H x s = 0) ↔ -s.re = u s.im := by sorry

/-- A point to the right of the curve in the upper strip has activity in the upper half-plane. -/
theorem imageUpper (hc : CurveData κ u) (hs : s ∈ imageSide u) :
    0 < (activity κ s).im := by sorry

end
end MayerRatios.Cut
