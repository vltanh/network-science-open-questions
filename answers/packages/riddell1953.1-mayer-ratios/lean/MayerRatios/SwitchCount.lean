module

public import MayerRatios.SwitchDefs
public import MayerRatios.BarrierDensity
public import MayerRatios.BarrierPersistence

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b p : ℝ} {s t : ℂ}

/-- Local counting near a change of simple dominant root in the open upper half-plane. -/
theorem localCount {κ : Fluid} {P : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ P upper) (hP : ∀ z ∈ upper, κ.H z (P z) = 0)
    (hs : s ∈ upper) (ht : t ∈ upper)
    (hd : ∀ w : ℂ, ‖w‖ ≤ 2 → s+(t-s)*w ∈ upper)
    (h₀ : κ.Leads s (P s)) {v : ℂ} (h₁ : κ.Leads t v) (hb : (P t).re < v.re) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ upper ∧
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℝ in atTop, zerosAtLeast (κ.Z L) K (η*L) := by sorry

end
end MayerRatios.Switch
