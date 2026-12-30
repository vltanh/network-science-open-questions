module

public import MayerRatios.RodsDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The phase of the partition function advances by at most arg z over one core length. -/
theorem positivePhase {m : ℕ} {w b : ℕ → ℝ} {z : ℂ} {Z : ℕ → ℂ}
    (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (hb : ∀ i, 0 ≤ b i) (hz : 0 < z.im) (he : Evolution m w b z Z) :
    (∀ n, Z n ≠ 0) ∧ (∀ i j, i ≤ j → j ≤ i+m+1 → Turn z (Z i) (Z j)) := by sorry

end
end MayerRatios.Rods
