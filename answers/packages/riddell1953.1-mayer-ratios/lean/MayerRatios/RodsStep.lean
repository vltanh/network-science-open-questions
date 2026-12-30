module

public import MayerRatios.RodsDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The finite grid partition function satisfies the delayed recurrence for any site masses. -/
theorem gridStep {μ : Measure Axis} [IsFiniteMeasure μ] {m : ℕ} {w : ℕ → ℝ}
    (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    {a : Axis → ℕ} (ha : Measurable a) (z : ℂ) :
    Evolution m w (fun i => μ.real {x | a x = i}) z (partition μ m w a z) := by sorry

end
end MayerRatios.Rods
