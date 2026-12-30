module

public import MayerRatios.SwitchPhase
public import MayerRatios.BarrierThreshold

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b p : ℝ} {s t : ℂ}

/-- No competitor can lie strictly to the right on the real part of the boundary. -/
theorem realSide (hp : 0 < p) (hp' : p ≤ 1) (hs : s ∈ region p) (hy : s.im = 0) :
    noRight p s := by sorry

end
end MayerRatios.Switch
