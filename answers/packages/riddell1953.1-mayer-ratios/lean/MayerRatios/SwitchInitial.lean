module

public import MayerRatios.SwitchDefs

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b : ℝ} {w : ℂ}

/-- Sinc controls the derivative at the fixed roots. -/
theorem sincSlope (hy : 0 < y) (hp : y < Real.pi) :
    0 < Real.sinc y + c y ∧ ∀ v : ℝ, 0 ≤ v → v < y → Real.sinc y < Real.sinc v := by sorry

/-- The reference equation has no roots in the open right half-plane. -/
theorem initial (hy : 0 < y) (hp : y < Real.pi) : ¬ ahead y 0 := by sorry

end
end MayerRatios.Switch
