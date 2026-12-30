module

public import MayerRatios.FocalDefs
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.LocallyPathConnected

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

open OpenPartialHomeomorph

private lemma punctured {z : ℂ} {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball z r \ {z}) := by
  let h := univBall z r
  have hs : h.source = Set.univ := univBall_source z r
  have ht : h.target = ball z r := univBall_target z hr
  have hh : h '' ({0}ᶜ : Set ℂ) = ball z r \ {z} := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hm : v ∈ h.source := hs.symm ▸ Set.mem_univ _
      refine ⟨ht ▸ h.map_source hm,fun he => hv ?_⟩
      change h v = z at he
      change v = 0
      rw [← h.left_inv hm, he, univBall_symm_apply_center]
    · rintro ⟨hw, hn⟩
      have hm : w ∈ h.target := ht.symm ▸ hw
      refine ⟨h.symm w, ?_, h.right_inv hm⟩
      intro he
      apply hn
      change h.symm w = 0 at he
      change w = z
      rw [← h.right_inv hm, he, univBall_apply_zero]
  rw [← hh]
  exact ((Set.countable_singleton (0:ℂ)).isConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])).2.image _ (continuous_univBall _ _).continuousOn

private lemma join {G : Set ℂ} {s z : ℂ}
    (hc : z ∈ closure (connectedComponentIn G s))
    (h : ∀ᶠ w in 𝓝[≠] z, w ∈ G) :
    (∀ᶠ w in 𝓝[≠] z, w ∈ connectedComponentIn G s) ∧
      (z ∈ G → z ∈ connectedComponentIn G s) := by
  obtain ⟨r, hr, hb⟩ := nhds_basis_ball.eventually_iff.mp (eventually_nhdsWithin_iff.mp h)
  obtain ⟨w, hw, hV⟩ := mem_closure_iff.mp hc (ball z r) isOpen_ball (mem_ball_self hr)
  rw [connectedComponentIn_eq hV]
  by_cases hz : z ∈ G
  · have hm : ball z r ⊆ G := by
      intro y hy
      by_cases he : y = z
      · exact he.symm ▸ hz
      exact hb hy he
    have hi := isPreconnected_ball.subset_connectedComponentIn hw hm
    refine ⟨eventually_nhdsWithin_iff.mpr ?_, fun _ => hi (mem_ball_self hr)⟩
    filter_upwards [ball_mem_nhds z hr] with y hy _
    exact hi hy
  have hne : w ≠ z := by
    rintro rfl
    exact hz (connectedComponentIn_subset G s hV)
  have hm : ball z r \ {z} ⊆ G := fun _ hy => hb hy.1 hy.2
  have hi := (punctured hr).subset_connectedComponentIn ⟨hw,hne⟩ hm
  refine ⟨eventually_nhdsWithin_iff.mpr ?_,fun h => (hz h).elim⟩
  filter_upwards [ball_mem_nhds z hr] with y hy hn
  exact hi ⟨hy,hn⟩

private lemma detours {U G : Set ℂ} (hc : IsPreconnected U) (ho : IsOpen G)
    (hi : (U ∩ G).Nonempty) (h : ∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, w ∈ G) :
    ∃ V : Set ℂ, IsOpen V ∧ IsPathConnected V ∧ V ⊆ G ∧
      (∀ z ∈ U, ∀ᶠ w in 𝓝[≠] z, w ∈ V) ∧ U ∩ G ⊆ V := by
  obtain ⟨s, hs, hg⟩ := hi
  let V := connectedComponentIn G s
  have hv : IsOpen V := ho.connectedComponentIn
  have hm : s ∈ V := mem_connectedComponentIn hg
  have hsub : U ⊆ interior (closure V) := by
    refine hc.subset_of_closure_inter_subset isOpen_interior
      ⟨s, hs, mem_interior_iff_mem_nhds.mpr (mem_of_superset (hv.mem_nhds hm) subset_closure)⟩ ?_
    rintro z ⟨hz, hu⟩
    have hh : z ∈ closure V := closure_minimal interior_subset isClosed_closure hz
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp (join hh (h z hu)).1] with w hw
    by_cases he : w = z
    · exact he.symm ▸ hh
    exact subset_closure (hw he)
  have j (z : ℂ) (hz : z ∈ U) := join (interior_subset (hsub hz)) (h z hz)
  exact ⟨V,hv,hv.isConnected_iff_isPathConnected.mp
    ⟨⟨_,hm⟩,isPreconnected_connectedComponentIn⟩, connectedComponentIn_subset G s,
    fun z hz => (j z hz).1,fun _ hz => (j _ hz.1).2 hz.2⟩

/-- A connected approach through the upper half-plane can avoid the critical points. -/
theorem access {A : ℂ → ℂ} {x e : ℝ} {U : Set ℂ} {a : ℂ}
    (hx : AnalyticAt ℂ A (x:ℂ)) (hdx : deriv A (x:ℂ) ≠ 0)
    (he : 0 < e) (ha : AnalyticOnNhd ℂ A U) (hc : IsPreconnected U)
    (hm : a ∈ U) (hu : ∀ s ∈ U, 0 < (A s).im)
    (hv : ∀ y ∈ Set.Ioc (0:ℝ) e, vertical x y ∈ U)
    (hd : deriv (deriv A) a ≠ 0) :
    ∃ V : Set ℂ, IsOpen V ∧ IsPathConnected V ∧ AnalyticOnNhd ℂ A V ∧
      (∀ s ∈ V, 0 < (A s).im ∧ deriv A s ≠ 0) ∧ (∀ᶠ s in 𝓝[≠] a, s ∈ V) ∧
      ∀ᶠ y : ℝ in 𝓝[>] 0, vertical x y ∈ V := by
  let G := {s : ℂ | AnalyticAt ℂ A s ∧ 0 < (A s).im ∧ deriv A s ≠ 0}
  have hG : IsOpen G := by
    apply isOpen_iff_mem_nhds.mpr
    rintro s ⟨ha',hu',hd'⟩
    exact ha'.eventually_analyticAt.and ((((continuous_im.tendsto _).comp
      ha'.continuousAt).eventually (eventually_gt_nhds hu')).and
        (ha'.deriv.continuousAt.eventually_ne hd'))
  have hi : ∀ᶠ y : ℝ in 𝓝[>] 0, vertical x y ∈ U ∩ G := by
    have ht : Tendsto (vertical x) (𝓝[>] 0) (𝓝 (x:ℂ)) := by
      have h : Continuous (vertical x) := by unfold vertical; fun_prop
      simpa [vertical] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [Ioc_mem_nhdsGT he, ht.eventually (hx.deriv.continuousAt.eventually_ne hdx)]
      with y hy h'
    exact ⟨hv y hy,ha _ (hv y hy),hu _ (hv y hy),h'⟩
  obtain ⟨r, hr, hb⟩ := nhds_basis_ball.eventually_iff.mp (ha _ hm).eventually_analyticAt
  have hc' := hc.union a hm (mem_ball_self hr) isPreconnected_ball
  have ha' : AnalyticOnNhd ℂ (deriv A) (U ∪ ball a r) :=
    fun z hz => (hz.elim (ha z) (fun h => hb h)).deriv
  have hpun (z : ℂ) (hz : z ∈ U) : ∀ᶠ w in 𝓝[≠] z, w ∈ G := by
    have hne : ∀ᶠ w in 𝓝[≠] z, deriv A w ≠ 0 := by
      apply (ha z hz).deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      intro h
      have h₀ := ha'.eqOn_of_preconnected_of_eventuallyEq
        (fun _ _ => analyticAt_const) hc' (Or.inl hz) h
      have h₁ : deriv A =ᶠ[𝓝 a] (fun _ => 0) := by
        filter_upwards [ball_mem_nhds a hr] with w hw
        exact h₀ (Or.inr hw)
      exact hd (h₁.deriv_eq.trans (deriv_const _ _))
    have h₂ := ((continuous_im.tendsto _).comp (ha z hz).continuousAt).eventually
      (eventually_gt_nhds (hu _ hz))
    exact (ha z hz).eventually_analyticAt.filter_mono nhdsWithin_le_nhds |>.and
      ((h₂.filter_mono nhdsWithin_le_nhds).and hne)
  obtain ⟨y,hy⟩ := hi.exists
  obtain ⟨V,h₁,h₂,h₃,h₄,h₅⟩ := detours hc hG ⟨_,hy⟩ hpun
  exact ⟨V,h₁,h₂,fun _ h => (h₃ h).1,fun _ h => (h₃ h).2,h₄ _ hm,hi.mono fun _ h => h₅ h⟩

end
end MayerRatios.Focal
