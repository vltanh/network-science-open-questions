module

public import MayerRatios.RodsConvexDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Failure of log concavity is witnessed by an atomic measure on facing triples. -/
theorem facingObstruction {τ : Measure ℝ} (ht : Thresholds 1 τ) (hc : ¬ LogGaps τ) :
    ∃ x h d t : ℝ, 1 ≤ x ∧ 0 < h ∧ h < 1 ∧ 1 ≤ d ∧ d < 1+h ∧
      0 < allowed τ d ∧ 0 < t ∧
      ∃ z : ℂ, 0 < z.im ∧ grand (atSites (facing x h d (allowed τ d) t)) τ none z = 0 := by sorry

end
end MayerRatios.Rods
