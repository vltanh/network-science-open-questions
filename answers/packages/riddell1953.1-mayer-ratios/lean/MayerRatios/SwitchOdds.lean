module

public import MayerRatios.SwitchCrossing

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b : ℝ} {w : ℂ}

/-- The crossing set is nonempty and bounded away from zero in the odds variable. -/
theorem critical : 0 < threshold := by sorry

/-- Below or at the critical odds no translated root is strictly to the right. -/
theorem lowOdds (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (hk : odds y b ≤ threshold) : ¬ ahead y b := by sorry

/-- Above the threshold a translated root is strictly to the right for some frequency. -/
theorem highOdds {K : ℝ} (hk : threshold < K) :
    ∃ y b, 0 < y ∧ y < Real.pi ∧ 0 < c y ∧ 0 < b ∧ K = odds y b ∧ ahead y b := by sorry

end
end MayerRatios.Switch
