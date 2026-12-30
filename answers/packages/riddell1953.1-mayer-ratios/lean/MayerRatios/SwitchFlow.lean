module

public import MayerRatios.SwitchDirection
public import MayerRatios.SwitchBranch
public import MayerRatios.RodsIsolate

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b : ℝ} {w : ℂ}

/-- A root in the right half-plane persists for nearby parameters. -/
theorem forwardOpen (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (he : ahead y b) : ∀ᶠ r in 𝓝 b, ahead y r := by sorry

/-- At a parameter without a root on the right, a local loss of this property is
possible only at a crossing and only for increasing parameters. -/
theorem backwardClosed (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (he : ¬ ahead y b) : ∀ᶠ r in 𝓝 b, ahead y r → enters y b ∧ b < r := by sorry

/-- A crossing creates a root in the open right half-plane immediately to its right. -/
theorem atCrossing (hy : 0 < y) (hp : y < Real.pi) (he : enters y b) :
    ∀ᶠ r in 𝓝[>] b, ahead y r := by sorry

end
end MayerRatios.Switch
