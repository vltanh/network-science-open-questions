module

public import MayerRatios.SwitchTranslate
public import MayerRatios.BarrierCut

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold

variable {y b p : ℝ} {s t : ℂ}

/-- A boundary point above the threshold gives a competitor at a nonreal activity. -/
theorem loss (hp : 0 < p) (hp' : p ≤ 1) (hk : threshold < ratio p)
    {P : ℂ → ℂ} (ha : AnalyticOnNhd ℂ P (cut (radius (barrier 1 p))))
    (he : ∀ z ∈ cut (radius (barrier 1 p)), H 1 p z (P z) = 0)
    (hx : ∀ x : ℝ, 0 < x → (P x).im = 0 ∧ 0 < (P x).re) :
    ∃ z ∈ upper, ∃ w, H 1 p z w = 0 ∧ (P z).re < w.re := by sorry

end
end MayerRatios.Switch
