module

public import MayerRatios.CutNear

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold
open scoped ComplexConjugate

lemma Cut.many {κ : Fluid} {P : ℂ → ℂ} {r : ℝ} (hb : Cut.Branch κ P r)
    (he : Cut.across κ 0) :
    ∃ A : Set ℂ, IsCompact A ∧ (∀ z ∈ A, 0 < z.im) ∧
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℝ in atTop, zerosAtLeast (κ.Z L) A (η*L) := by
  obtain ⟨z,hz,w,hw,hw'⟩ := (Cut.comparison hb le_rfl).mpr he
  rw [add_zero] at hw'
  have h₀ := Switch.seed hb.pos hb.analytic hb.root hb.real
  have h₁ : ∀ z ∈ Switch.upper, κ.H z (P z) = 0 := fun _ hu => hb.root _ (Switch.upper_cut _ hu)
  have ha := hb.analytic.mono (Switch.upper_cut _)
  obtain ⟨s,hs,t,hₜ,hd,h₀',v,h₁',hv⟩ := Cut.pairOfLeaders ha h₁ h₀ ⟨z,hz,w,hw,hw'⟩
  obtain ⟨A,hA,hU,hg⟩ := Switch.localCount ha h₁ hs hₜ hd h₀' h₁' hv
  exact ⟨A,hA,fun _ hu => hU hu,hg⟩

set_option maxHeartbeats 600000 in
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
          zerosAtLeast (gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L))) A (η*L)) := by
  let κ := Fluid.ofLaw ht
  obtain ⟨P,hb,hx⟩ := Cut.principal κ
  obtain ⟨hf,hl⟩ := law_laplace κ
  refine ⟨P,hb.analytic,hx,?_,?_,?_⟩
  · intro d hd
    simpa only [Cut.overtakes,Cut.across,Fluid.H,sub_eq_zero] using! Cut.comparison hb hd
  · intro hn
    have h : ¬ Cut.across κ 0 := by simpa only [Cut.across,Fluid.H,sub_eq_zero] using! hn
    have h₀ := Cut.dominant hb h
    refine ⟨?_,withoutZeros hf hl h₀⟩
    intro z hz
    obtain ⟨he,hd,hs⟩ := h₀ z hz
    exact ⟨sub_eq_zero.mp he,hd,fun t ht' => hs t (sub_eq_zero.mpr ht')⟩
  intro h
  have he : Cut.across κ 0 := by simpa only [Cut.across,Fluid.H,sub_eq_zero] using! h
  have h₁ := Cut.many hb he
  exact h₁

end
end MayerRatios
