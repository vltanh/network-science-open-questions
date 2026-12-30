module

public import MayerRatios.ConcaveTie
public import MayerRatios.BarrierCut
public import MayerRatios.ConcaveDensity

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Threshold Barrier

/-- Log concavity of the threshold law excludes limiting zeros off the negative cut. -/
theorem concaveZeros {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (hl : ∀ u v h : ℝ, u+h ≤ v → 0 < h →
      τ.real (Set.Ico u (u+h)) * τ.real (Set.Ico (v+h) (v+2*h)) ≤
      τ.real (Set.Ico (u+h) (u+2*h)) * τ.real (Set.Ico v (v+h))) :
    ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, z.im ≠ 0 ∨ -radius (thresholdGas τ) < z.re) →
      ∀ᶠ L : ℝ in atTop, ∀ z ∈ K,
        gasSum (thresholdGas τ) (Set.Icc 0 (fun _ => L)) z ≠ 0 := by
  let κ := Fluid.ofLaw ht
  obtain ⟨hf,hb⟩ := law_laplace κ
  have hr := (activityLaw (by decide) hf).1
  obtain ⟨P,ha,he,hi,hx⟩ := branch ht
  have h₁ : ∀ z ∈ cut (radius κ.f), κ.H z (P z) = 0 := fun z hz => sub_eq_zero.mpr (he z hz)
  have h₂ : ∀ z : ℂ, 0 < z.im → 0 < (P z).im ∧ (P z).im < Real.pi := by
    simpa using hi
  have h₃ (x : ℝ) (h : 0 < x) : (P x).im = 0 ∧ 0 < (P x).re := by
    have he' := hx (Real.log x)
    rw [Real.exp_log h] at he'
    rw [he',Complex.ofReal_im,Complex.ofReal_re]
    exact ⟨rfl,(threshold_pressure ht _).1⟩
  have hd := lead_cut (κ := κ) hr ha h₁ (fun _ hz _ =>
    Concave.noCutTie (κ := κ) hl hr ha h₁ h₂ h₃ hz)
  exact fun K hk hK => withoutZeros hf hb hd K hk (fun ⦃z⦄ hz => hK z hz)

end
end MayerRatios
