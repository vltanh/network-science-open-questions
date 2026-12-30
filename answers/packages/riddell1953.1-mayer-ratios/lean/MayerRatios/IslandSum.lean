module

public import MayerRatios.IslandDefs

@[expose] public section

namespace MayerRatios.Rods.Islands

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The gas with uniformly scaled activity measure on the union of the intervals. -/
theorem uniformSum {τ : Measure ℝ} (ht : Thresholds 1 τ) (A : Sites) (b : ℝ)
    (hb : 0 ≤ b) :
    IsFiniteMeasure (volume.restrict (region A)) ∧ ∀ z : ℂ,
      grand (ENNReal.ofReal b • volume.restrict (region A)) τ none z =
        gasSum (thresholdGas τ) (region A) (b*z) := by sorry

end
end MayerRatios.Rods.Islands
