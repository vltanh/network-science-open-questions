module

public import MayerRatios.FocalDefs

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

/-- A simple zero survives a small holomorphic perturbation on a single disk. -/
theorem simpleStable {G : ℂ → ℂ} {c : ℂ} (ha : AnalyticAt ℂ G c)
    (h : G c = 0) (hd : deriv G c ≠ 0) {V : Set ℂ} (hv : V ∈ 𝓝 c) :
    ∃ r ε : ℝ, 0 < r ∧ 0 < ε ∧ closedBall c r ⊆ V ∧
      ∀ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedBall c r) →
        (∀ w ∈ closedBall c r, ‖F w - G w‖ < ε) →
        ∃ t ∈ closedBall c r, F t = 0 ∧ deriv F t ≠ 0 := by sorry

/-- At a simple critical point the inverse has a square-root coordinate. -/
theorem coordinate {A : ℂ → ℂ} {c : ℂ} (ha : AnalyticAt ℂ A c)
    (hd : deriv A c = 0) (h₂ : deriv (deriv A) c ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u c ∧ u c = 0 ∧ deriv u c ≠ 0 ∧
      ∀ᶠ s in 𝓝 c, A s = A c + u s ^ 2 := by sorry

end
end MayerRatios.Focal
