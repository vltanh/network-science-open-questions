module

public import MayerRatios.FocalDefs

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

/-- A connected approach through the upper half-plane can avoid the critical points. -/
theorem access {A : ℂ → ℂ} {x e : ℝ} {U : Set ℂ} {a : ℂ}
    (hx : AnalyticAt ℂ A (x:ℂ)) (hdx : deriv A (x:ℂ) ≠ 0)
    (he : 0 < e) (ha : AnalyticOnNhd ℂ A U) (hc : IsPreconnected U)
    (hm : a ∈ U) (hu : ∀ s ∈ U, 0 < (A s).im)
    (hv : ∀ y ∈ Set.Ioc (0:ℝ) e, vertical x y ∈ U)
    (hd : deriv (deriv A) a ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ IsPathConnected V ∧ AnalyticOnNhd ℂ A V ∧
      (∀ s ∈ V, 0 < (A s).im ∧ deriv A s ≠ 0) ∧ (∀ᶠ s in 𝓝[≠] a, s ∈ V) ∧
      ∀ᶠ y : ℝ in 𝓝[>] 0, vertical x y ∈ V := by sorry

end
end MayerRatios.Focal
