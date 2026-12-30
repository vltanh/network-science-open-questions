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

/-- A fixed positive gain confines the characteristic roots to a compact set. -/
theorem compactPairs (hc : CurveData κ u) (hd : 0 < d) :
    IsCompact {w : ℂ × ℂ | w.1 ∈ closedSide u ∧ same κ w.1 w.2 ∧ w.1.re + d ≤ w.2.re} := by sorry

end
end MayerRatios.Cut
