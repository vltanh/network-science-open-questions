module

public import MayerRatios.CutComparison
public import MayerRatios.CutMove

@[expose] public section

namespace MayerRatios.Cut

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

variable {κ : Fluid} {u : ℝ → ℝ} {P : ℂ → ℂ} {r d : ℝ} {z s t : ℂ}

/-- If the comparison passes everywhere on the cut, the continued pressure dominates. -/
theorem dominant (hb : Branch κ P r) (hn : ¬ across κ 0) :
    ∀ z ∈ cut r, κ.Leads z (P z) := by sorry

end
end MayerRatios.Cut
