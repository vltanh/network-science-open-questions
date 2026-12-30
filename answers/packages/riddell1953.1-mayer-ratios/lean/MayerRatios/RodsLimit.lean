module

public import MayerRatios.RodsDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The threshold probabilities of the grid cells sum to one, including the endpoint cell. -/
theorem gridMass {τ : Measure ℝ} (ht : Thresholds 1 τ) {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ range (m+1), Concave.Mesh.weight τ 0 m i = 1 := by sorry

/-- Grid coefficients are bounded by ideal-gas coefficients and converge up to either wall. -/
theorem coefficientLimit {μ : Measure Axis} [IsFiniteMeasure μ]
    {τ : Measure ℝ} (ht : Thresholds 1 τ) (hl : Concave.IntervalLaw τ)
    (s : Option ℝ) (r : ℕ) :
    let A := fun m => discrete μ m (Concave.Mesh.weight τ 0 m) (point m) (cutoff m s) r
    Tendsto A atTop (𝓝 (coefficient μ τ s r)) ∧
    ∀ m > 0, 0 ≤ A m ∧ A m ≤ μ.real Set.univ ^ r / r.factorial := by sorry

end
end MayerRatios.Rods
