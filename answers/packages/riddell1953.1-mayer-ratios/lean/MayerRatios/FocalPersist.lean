module

public import MayerRatios.FocalLocal

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

theorem persist {b x e : ℝ} {K : Set ℂ} {c : ℂ} (hb : b ∈ Set.Icc (3:ℝ) 6)
    (h : Route b x e K c) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f, Law f → distance b f < δ →
      ∃ (R : ℝ) (A : ℂ → ℂ) (U : Set ℂ) (a : ℂ),
        x ∈ Set.Ioo 0 R ∧ (A x).re ∈ Set.Ioo 0 R ∧ RealInverse f A R ∧
        AnalyticOnNhd ℂ A U ∧ IsPreconnected U ∧ a ∈ U ∧
        (∀ s ∈ U, 0 < (A s).im) ∧ (∀ y ∈ Set.Ioc (0:ℝ) e, vertical x y ∈ U) ∧
        deriv A a = 0 ∧ deriv (deriv A) a ≠ 0 := by sorry

end
end MayerRatios.Focal
