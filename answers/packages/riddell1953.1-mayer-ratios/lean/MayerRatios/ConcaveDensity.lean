module

public import MayerRatios.ConcaveDefs

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Log-concave densities give log-concave interval masses. -/
theorem densityLaw {f : ℝ → ℝ} (hi : Integrable f) (hn : ∀ t, 0 ≤ f t)
    (hc : ∀ u v h : ℝ, u ≤ v → 0 < h → f u * f (v+h) ≤ f (u+h) * f v) :
    IntervalLaw (volume.withDensity (fun t => ENNReal.ofReal (f t))) := by sorry

end
end MayerRatios.Concave
