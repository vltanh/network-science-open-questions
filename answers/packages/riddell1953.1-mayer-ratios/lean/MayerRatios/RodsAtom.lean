module

public import MayerRatios.RodsConvexDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The partition integral over an atomic activity measure is the site polynomial. -/
theorem sitesIntegral {τ : Measure ℝ} (ht : Thresholds 1 τ) (A : Sites)
    (ha : ∀ p ∈ A, 0 ≤ p.2) :
    IsFiniteMeasure (atSites A) ∧ ∀ z : ℂ, grand (atSites A) τ none z = evaluate τ z A := by sorry

end
end MayerRatios.Rods
