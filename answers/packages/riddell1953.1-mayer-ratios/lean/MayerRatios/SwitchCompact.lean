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

/-- A fixed positive gain in real part confines a pair to a compact set. -/
theorem compactPairs (hp : 0 < p) (hp' : p ≤ 1) {δ : ℝ} (hd : 0 < δ) :
    IsCompact {u : ℂ × ℂ | u.1 ∈ region p ∧ pair p u.1 u.2 ∧ u.1.re+δ ≤ u.2.re} := by sorry

end
end MayerRatios.Switch
