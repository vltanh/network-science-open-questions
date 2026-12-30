module

public import MayerRatios.FocalDefs
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

namespace MayerRatios.Focal.Disk

open Filter Topology Metric
open scoped Classical
noncomputable section

variable {G F : ℂ → ℂ} {c t : ℂ} {r ε : ℝ}

lemma choose_disk (ha : AnalyticAt ℂ G c) (hd : deriv G c ≠ 0)
    {V : Set ℂ} (hv : V ∈ 𝓝 c) :
    ∃ r : ℝ, 0 < r ∧ closedBall c r ⊆ V ∧ AnalyticOnNhd ℂ G (closedBall c r) ∧
      (∀ w ∈ closedBall c r, ‖deriv G c‖/2 < ‖deriv G w‖) ∧
      ∃ m : ℝ, 0 < m ∧ ∀ w ∈ sphere c (r/2), m ≤ ‖G w‖ := by
  have hn : ∀ᶠ w in 𝓝[≠] c, G w ≠ 0 := by
    apply ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro he
    have h : G =ᶠ[𝓝 c] (fun _ => 0) := he
    exact hd (by rw [h.deriv_eq,deriv_const])
  have hl := ha.deriv.continuousAt.norm.eventually
    (eventually_gt_nhds (half_lt_self (norm_pos_iff.mpr hd)))
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((show ∀ᶠ w in 𝓝 c, w ∈ V from hv).and
      (ha.eventually_analyticAt.and (hl.and (eventually_nhdsWithin_iff.mp hn))))
  have h₁ : AnalyticOnNhd ℂ G (closedBall c r) := fun _ hw => (h hw).2.1
  have hs : sphere c (r/2) ⊆ closedBall c r :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hr.le))
  refine ⟨r,hr,fun _ hw => (h hw).1,h₁,fun _ hw => (h hw).2.2.1,?_⟩
  apply (isCompact_sphere c (r/2)).exists_forall_le' (h₁.continuousOn.norm.mono hs)
  intro w hw
  refine norm_pos_iff.mpr ((h (hs hw)).2.2.2 ?_)
  intro hwc
  apply (half_pos hr).ne
  simpa only [show w = c from hwc,dist_self] using mem_sphere.mp hw

/-- A zero-free perturbation would make the quotient error small on the circle
and equal to one at the centre. -/
lemma zero_inside (hr : 0 < r) (ha : AnalyticOnNhd ℂ G (closedBall c r))
    (h : G c = 0) (hf : AnalyticOnNhd ℂ F (closedBall c r))
    (he : ∀ w ∈ sphere c r, ‖F w - G w‖ < ‖G w‖ / 3) :
    ∃ t ∈ ball c r, F t = 0 := by
  by_contra! hne
  have hn (w : ℂ) (hw : w ∈ closedBall c r) : F w ≠ 0 := by
    rcases (mem_closedBall.mp hw).lt_or_eq with hlt | heq
    · exact hne w (mem_ball.mpr hlt)
    intro hz
    have hl := he w (mem_sphere.mpr heq)
    rw [hz,zero_sub,norm_neg] at hl
    linarith only [hl,norm_nonneg (G w)]
  have hq : DifferentiableOn ℂ (fun w => 1 - G w / F w) (closure (closedBall c r)) := by
    rw [isClosed_closedBall.closure_eq]
    exact (differentiable_const (c := (1:ℂ))).differentiableOn.sub
      (ha.differentiableOn.div hf.differentiableOn hn)
  have hb (w : ℂ) (hw : w ∈ sphere c r) : ‖1 - G w / F w‖ < 1/2 := by
    have hn' := hn w (sphere_subset_closedBall hw)
    rw [one_sub_div hn',norm_div,div_lt_iff₀ (norm_pos_iff.mpr hn')]
    have hl := norm_sub_norm_le (G w) (F w)
    rw [norm_sub_rev] at hl
    linarith only [hl,he w hw]
  have h₁ := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    hq.diffContOnCl (fun w hw => (hb w (frontier_closedBall_subset_sphere hw)).le)
    (subset_closure (mem_closedBall_self hr.le))
  norm_num [h] at h₁

/-- The half-radius circles about points of the inner disk stay in the outer disk. -/
lemma derivative_error (hr : 0 < r) (ha : AnalyticOnNhd ℂ G (closedBall c r))
    (hf : AnalyticOnNhd ℂ F (closedBall c r))
    (he : ∀ w ∈ closedBall c r, ‖F w - G w‖ < ε) (ht : t ∈ closedBall c (r/2)) :
    ‖deriv F t - deriv G t‖ ≤ ε / (r/2) := by
  have hs : closedBall t (r/2) ⊆ closedBall c r := by
    apply closedBall_subset_closedBall'
    linarith only [mem_closedBall.mp ht]
  have ht' := hs (mem_closedBall_self (half_pos hr).le)
  rw [← deriv_sub (hf t ht').differentiableAt (ha t ht').differentiableAt]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
    ((hf.differentiableOn.sub ha.differentiableOn).diffContOnCl_ball hs)
    (fun w hw => (he w (hs (sphere_subset_closedBall hw))).le)

end
end MayerRatios.Focal.Disk
