module

public import MayerRatios.ConcaveDefs

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Passing the comparison to tilted laws by a partition into equal cells. -/
theorem continuousWave (hg : GridComparison) {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (hl : IntervalLaw τ) (x y v : ℝ) (hy : 0 < y) (hp : y < Real.pi) (hv : y ≤ v) :
    ‖Threshold.F τ (-((x:ℂ) + (v:ℂ)*Complex.I))‖ ≤
    ‖Threshold.F τ (-((x:ℂ) + (y:ℂ)*Complex.I))‖ := by sorry

end
end MayerRatios.Concave
