module

public import MayerRatios.BarrierDomRoot
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Metric Barrier.Dominance

/-- A limit that is nonzero somewhere cannot develop an isolated zero inside a common zero-free domain. -/
lemma isolated {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {U : Set ℂ}
    (hg : Differentiable ℂ G) {w₀ : ℂ} (h₀ : G w₀ ≠ 0) (ho : IsOpen U)
    (hf : ∀ᶠ m in atTop, Differentiable ℂ (F m) ∧ ∀ z ∈ U, F m z ≠ 0)
    (ht : ∀ z : ℂ, Tendsto (fun x : ℕ × ℂ => F x.1 x.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (G z))) {z : ℂ} (hz : z ∈ U) :
    G z ≠ 0 := by
  intro h
  have hp : ∀ᶠ w in 𝓝[≠] z, G w ≠ 0 := by
    refine (hg.analyticAt z).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he => h₀ ?_
    exact (show AnalyticOnNhd ℂ G Set.univ from fun a _ => hg.analyticAt a).eqOn_of_preconnected_of_eventuallyEq
      (fun _ _ => analyticAt_const) isPreconnected_univ (Set.mem_univ z) he (Set.mem_univ w₀)
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((ho.eventually_mem hz).and (eventually_nhdsWithin_iff.mp hp))
  have h₁ : ∀ᶠ m in atTop, ∀ w ∈ sphere z r, ‖1-G w / F m w‖ ≤ 1/2 := by
    apply compact_transfer (isCompact_sphere _ _)
    intro w hw
    have hn : G w ≠ 0 := (hb (sphere_subset_closedBall hw)).2
      (show w ≠ z by intro he; subst w; exact hr.ne (by simpa using hw))
    have hl := (tendsto_const_nhds (x := (1:ℂ))).sub
      ((hg.continuous.continuousAt.tendsto.comp tendsto_snd).div (ht w) hn)
    refine hl.norm.eventually (eventually_lt_nhds ?_) |>.mono (fun _ he => he.le)
    simp [hn]
  obtain ⟨m,⟨hd,hn⟩,hm⟩ := (hf.and h₁).exists
  have hd' : DifferentiableOn ℂ (fun w => 1-G w / F m w) (closure (closedBall z r)) := by
    rw [isClosed_closedBall.closure_eq]
    exact (differentiable_const (c := (1:ℂ))).differentiableOn.sub (hg.differentiableOn.div hd.differentiableOn
      (fun w hw => hn w (hb hw).1))
  have he := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    hd'.diffContOnCl (fun w hw => hm w (frontier_closedBall_subset_sphere hw))
    (subset_closure (mem_closedBall_self hr.le))
  norm_num [h] at he

end
end MayerRatios.Rods
