module

public import MayerRatios.SwitchDom
public import MayerRatios.SwitchCount

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold

variable {y b p : ℝ} {s t : ℂ}

/-- A change of dominance produces nearby simple dominant roots of different branches. -/
theorem neighbours (hp : 0 < p) (hp' : p ≤ 1) {P : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ P upper) (he : ∀ z ∈ upper, H 1 p z (P z) = 0)
    (h₀ : ∃ z ∈ upper, (square one_pos le_rfl hp hp').Leads z (P z))
    (h₁ : ∃ z ∈ upper, ∃ w, H 1 p z w = 0 ∧ (P z).re < w.re) :
    ∃ s ∈ upper, ∃ t ∈ upper, (∀ w : ℂ, ‖w‖ ≤ 2 → s+(t-s)*w ∈ upper) ∧
      (square one_pos le_rfl hp hp').Leads s (P s) ∧
      ∃ v, (square one_pos le_rfl hp hp').Leads t v ∧ (P t).re < v.re := by sorry

end
end MayerRatios.Switch
