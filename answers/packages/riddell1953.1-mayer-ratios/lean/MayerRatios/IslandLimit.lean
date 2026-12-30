module

public import MayerRatios.IslandDefs

@[expose] public section

namespace MayerRatios.Rods.Islands

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Dilating the centres before spreading the marks preserves jumps of the gap law. -/
theorem markLimit {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (ν : Measure Label) [IsFiniteMeasure ν] (n : ℕ) :
    Tendsto (fun m => coefficient (ν.map (spread m)) τ none n) atTop
      (𝓝 (coefficient (ν.map base) τ none n)) := by sorry

end
end MayerRatios.Rods.Islands
