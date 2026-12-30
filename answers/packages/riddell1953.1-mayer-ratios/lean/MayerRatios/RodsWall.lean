module

public import MayerRatios.RodsDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Interlacing in determinant form for the partition functions of nearby half-lines. -/
theorem wallTurn {μ : Measure Axis} [IsFiniteMeasure μ] {τ : Measure ℝ}
    (ht : Thresholds 1 τ) (hl : Concave.IntervalLaw τ)
    {x y : ℝ} (hx : x ≤ y) (hy : y ≤ x+1) {z : ℂ} (hz : 0 < z.im) :
    Turn z (grand μ τ (some x) z) (grand μ τ (some y) z) := by sorry

end
end MayerRatios.Rods
