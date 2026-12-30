module

public import MayerRatios.FocalPersist
public import MayerRatios.FocalRoute
public import MayerRatios.FocalAccess

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Focal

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
          ∀ᶠ s in 𝓝 a, A s = A a + u s ^ 2 := by
  filter_upwards [hard_route, Ioc_mem_nhdsGT (show (3:ℝ) < 6 by norm_num)] with b hh hb
  obtain ⟨x, e, K, c, h⟩ := hh
  obtain ⟨δ, hδ, ht⟩ := persist ⟨hb.1.le, hb.2⟩ h
  refine ⟨δ, hδ, ?_⟩
  intro f hf hr hd
  obtain ⟨R,A,U,a,hx,hA,hR,ha,hc,hm,hu,hv,h₁,h₂⟩ := ht f ⟨hf,hr⟩ hd
  have hm' := Set.Ioo_subset_Icc_self hx
  have hn : deriv A (x:ℂ) ≠ 0 := by
    intro hz
    have hh := hR.slope _ hm'
    simp [hz] at hh
  obtain ⟨V,ho,hp,hA',hreg,he,hi⟩ :=
    access (hR.analytic _ ⟨x,hm',rfl⟩) hn h.rises ha hc hm hu hv h₂
  exact ⟨R,x,A,V,a,hx,hA,hR.analytic,fun t ht => ⟨hR.real t ht,hR.slope t ht⟩,
    hR.physical,ho,hp,hA',hreg,hi,he,ha _ hm,hu a hm,coordinate (ha _ hm) h₁ h₂⟩

end
end MayerRatios
