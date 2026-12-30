module

public import MayerRatios.Soften
public import MayerRatios.Strict
public import MayerRatios.Cycle

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Quantitative strictness of the tree upper bound, including triangle-free supports. -/
theorem strictGrowth {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let u := rooted f
    let h := (3/2-u 2) / Real.exp 1^2 + (2*u 2-u 3-1/3) / Real.exp 1^3
    0 < h ∧ growth f ≤ Real.exp (1-h) ∧ growth f < Real.exp 1 := by
  exact Strict.strictGrowth logLoss hd hf

/-- The exact range is realized in dimension one. -/
theorem growthRange :
    {a : ℝ | ∃ f : Space 1 → ℝ, Repulsive f ∧ a = growth f} =
      Set.Ico (Real.exp 1 / 2) (Real.exp 1) := by
  exact Soft.growthRange strictGrowth

end
end MayerRatios
