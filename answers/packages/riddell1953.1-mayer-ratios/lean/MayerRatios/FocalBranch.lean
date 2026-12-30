module

public import MayerRatios.FocalPersist
public import MayerRatios.FocalRoute
public import MayerRatios.FocalAccess

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

/-- An inverse from the physical pressure to a nonreal square-root branch point. -/
theorem squareBranch :
    ∀ᶠ b : ℝ in 𝓝[>] 3, ∃ δ : ℝ, 0 < δ ∧ ∀ f : Space 1 → ℝ, Repulsive f →
      (∀ x : Space 1, 6 ≤ |x 0| → f x = 0) →
      (∫ t : ℝ in Set.Icc 0 6, |f (fun _ => t) - shell b (fun _ => t)|) < δ →
      ∃ (R x : ℝ) (A : ℂ → ℂ) (V : Set ℂ) (a : ℂ),
        x ∈ Set.Ioo 0 R ∧ (A x).re ∈ Set.Ioo 0 R ∧
        AnalyticOnNhd ℂ A (Complex.ofReal '' Set.Icc 0 R) ∧
        (∀ t ∈ Set.Icc (0:ℝ) R, (A t).im = 0 ∧ 0 < (deriv A t).re) ∧
        (∀ z ∈ Set.Ioo (0:ℝ) R, physicalPressure f (Real.log z) ∈ Set.Ioo 0 R ∧
          A (physicalPressure f (Real.log z)) = z) ∧
        IsOpen V ∧ IsPathConnected V ∧ AnalyticOnNhd ℂ A V ∧
        (∀ s ∈ V, 0 < (A s).im ∧ deriv A s ≠ 0) ∧
        (∀ᶠ y : ℝ in 𝓝[>] 0, (x:ℂ) + y * Complex.I ∈ V) ∧ (∀ᶠ s in 𝓝[≠] a, s ∈ V) ∧
        AnalyticAt ℂ A a ∧ 0 < (A a).im ∧
        ∃ u : ℂ → ℂ, AnalyticAt ℂ u a ∧ u a = 0 ∧ deriv u a ≠ 0 ∧
          ∀ᶠ s in 𝓝 a, A s = A a + u s ^ 2 := by sorry

end
end MayerRatios
