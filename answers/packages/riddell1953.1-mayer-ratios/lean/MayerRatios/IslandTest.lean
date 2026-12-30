module

public import MayerRatios.IslandImage
public import MayerRatios.IslandSeries
public import MayerRatios.IslandSum
public import MayerRatios.RodsZeros

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Uniform activity on unions of at most six intervals tests convexity of the gap cost. -/
theorem intervals {τ : Measure ℝ} (ht : Thresholds 1 τ) :
    (∀ x h : ℝ, 0 < h → τ.real (Set.Iic x) * τ.real (Set.Iic (x+2*h)) ≤
      τ.real (Set.Iic (x+h))^2) ↔
    ∀ (A : List (ℝ × ℝ)), A.length ≤ 6 → ∀ z : ℂ,
      gasSum (thresholdGas τ) {x | ∃ p ∈ A, x 0 ∈ Set.Ico p.1 p.2} z = 0 →
      z.im = 0 ∧ z.re < 0 := by sorry

end
end MayerRatios
