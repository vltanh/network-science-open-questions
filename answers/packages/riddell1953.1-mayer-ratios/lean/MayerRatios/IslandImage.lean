module

public import MayerRatios.IslandDefs

@[expose] public section

namespace MayerRatios.Rods.Islands

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Marked points have the prescribed atomic law. Spreading the marks gives uniform
measure on the union for large m. -/
theorem markImage {A : Sites} (ha : ∀ p ∈ A, 0 < p.2) (hd : (A.map Prod.fst).Nodup) :
    IsFiniteMeasure (marks A) ∧ (marks A).map base = atSites A ∧
      ∀ᶠ m in atTop, (marks A).map (spread m) =
        ENNReal.ofReal ((u m ^ 2)⁻¹) • volume.restrict (region (A.map (attach m))) := by sorry

end
end MayerRatios.Rods.Islands
