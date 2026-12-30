module

public import MayerRatios.CutImage
public import MayerRatios.CutCompact

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

/-- Comparison at negative real activity detects any positive excess in the upper half-plane. -/
theorem comparison (hb : Branch κ P r) (hd : 0 ≤ d) :
    overtakes κ P d ↔ across κ d := by sorry

end
end MayerRatios.Cut
