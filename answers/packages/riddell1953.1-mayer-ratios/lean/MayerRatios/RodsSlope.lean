module

public import MayerRatios.RodsConvexDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The discretization preserves log concavity of the cumulative probabilities. -/
theorem gridConcave {τ : Measure ℝ} (ht : Thresholds 1 τ) (hc : LogGaps τ)
    {m : ℕ} (hm : 0 < m) : LogGrid (Concave.Mesh.weight τ 0 m) := by sorry

end
end MayerRatios.Rods
