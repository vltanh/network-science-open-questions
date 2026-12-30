module

public import MayerRatios.SwitchFlow

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b : ℝ} {w : ℂ}

/-- A competing root exists exactly after a crossing. -/
theorem crossing (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b) :
    ahead y b ↔ ∃ r, enters y r ∧ r < b := by sorry

end
end MayerRatios.Switch
