module

public import MayerRatios.CutLead
public import MayerRatios.SwitchTheorem

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

/-- Comparing roots only at negative real activities gives the limiting zero dichotomy. -/
theorem cutTest {τ : Measure ℝ} (ht : Thresholds 1 τ) :
    let B : ℂ → ℂ := fun s => ∫ t : ℝ, Complex.exp ((t:ℂ)*(-s)) ∂τ
    let ahead := fun d : ℝ => ∃ x : ℝ, x < 0 ∧ ∃ s t : ℂ,
      0 < s.im ∧ s.im < Real.pi ∧ s = x * B s ∧ t = x * B t ∧ s.re + d < t.re
    let D := {z : ℂ | z.im ≠ 0 ∨ -radius (thresholdGas τ) < z.re}
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P D ∧
      (∀ t : ℝ, P (Real.exp t) = (physicalPressure (thresholdGas τ) t : ℂ)) ∧
      (∀ d : ℝ, 0 ≤ d → ((∃ z : ℂ, 0 < z.im ∧ ∃ t : ℂ, t = z * B t ∧
        (P z).re + d < t.re) ↔ ahead d)) ∧
      (¬ ahead 0 → (∀ z ∈ D, P z = z * B (P z) ∧
        deriv (fun s => s - z * B s) (P z) ≠ 0 ∧
        ∀ t : ℂ, t = z * B t → t ≠ P z → t.re < (P z).re) ∧
        ∀ A : Set ℂ, IsCompact A → A ⊆ D → ∀ᶠ L : ℝ in atTop,
          ∀ z ∈ A, gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L)) z ≠ 0) ∧
      (ahead 0 → ∃ A : Set ℂ, IsCompact A ∧ (∀ z ∈ A, 0 < z.im) ∧
        ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℝ in atTop,
          zerosAtLeast (gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L))) A (η*L)) := by sorry

end
end MayerRatios
