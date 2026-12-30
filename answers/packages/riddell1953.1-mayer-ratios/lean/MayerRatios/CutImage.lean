module

public import MayerRatios.CutPhase
public import MayerRatios.SwitchLoss

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

/-- The pressure maps the upper half-plane onto the region to the right of the arc. -/
theorem image (hc : CurveData κ u) (hb : Branch κ P r) :
    P '' {z : ℂ | 0 < z.im} = imageSide u := by sorry

end
end MayerRatios.Cut
