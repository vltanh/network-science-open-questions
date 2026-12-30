module

public import MayerRatios.FocalDefs
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

variable {F : ℝ → ℂ → ℂ} {G : ℂ → ℂ}

namespace Scale

lemma uniform (h : Converges F G) {K : Set ℂ} (hk : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ w ∈ K, AnalyticAt ℂ (F L) w ∧ ‖F L w - G w‖ < ε := by
  apply Slit.compact_path hk
  intro w _
  have hw := (h.limit w).sub ((h.entire.continuous.tendsto w).comp tendsto_snd)
  rw [sub_self] at hw
  filter_upwards [h.regular w,hw.norm.eventually_lt_const (by simpa using he)] with p hp hp' _
  exact ⟨hp,hp'⟩

lemma derivative_bound (h : Converges F G) {z w : ℂ} {L ε : ℝ}
    (hw : dist w z < 1) (hL : ∀ u ∈ closedBall z 2, AnalyticAt ℂ (F L) u ∧ ‖F L u - G u‖ < ε) :
    dist (deriv (F L) w) (deriv G w) ≤ ε := by
  have hi : closedBall w 1 ⊆ closedBall z 2 := closedBall_subset_closedBall' (by linarith)
  have ha : AnalyticOnNhd ℂ (fun u => F L u - G u) (closedBall z 2) :=
    fun u hu => (hL u hu).1.fun_sub (h.entire.analyticAt u)
  have ht := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
    (ha.differentiableOn.diffContOnCl_ball hi) (C := ε)
    (fun u hu => (hL u (hi (sphere_subset_closedBall hu))).2.le)
  have hd := (hL w (hi (mem_closedBall_self zero_le_one))).1.differentiableAt
  rwa [deriv_fun_sub hd (h.entire w),div_one,← dist_eq_norm] at ht

lemma tilt_regular (w : ℂ) :
    ∀ᶠ p : ℝ × ℂ in (atTop : Filter ℝ) ×ˢ 𝓝 w, (p.1:ℂ) + p.2 ≠ 0 := by
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0:ℝ)),
    (Slit.Expansion.tendsto_divisor w).eventually_ne one_ne_zero] with p hp hq
  have hn := ofReal_ne_zero.mpr hp.ne'
  rw [← Slit.Expansion.divisor_mul hn]
  exact mul_ne_zero hn hq

lemma leading_entire : Differentiable ℂ leading := by unfold leading; fun_prop

lemma exp_center : exp (-center) = -1/2 := by
  rw [center,horizontal,vertical,Complex.exp_neg,Complex.exp_add,Complex.exp_pi_mul_I,
    ← ofReal_exp,Real.exp_log (by norm_num)]
  norm_num

lemma exp_double : exp (-2*center) = 1/4 := by
  rw [show -2*center = -center + -center by ring,Complex.exp_add,exp_center]
  ring

private lemma deriv_leading :
    deriv leading = fun z => -exp (-z) - 2*exp (-2*z) := by
  funext z
  have h₁ := (hasDerivAt_id' z).neg.cexp
  have h₂ := ((hasDerivAt_id' z).const_mul (-2)).cexp
  refine (h₁.add h₂).deriv.trans ?_
  simp only [Pi.neg_apply]
  ring

lemma first : deriv leading center = 0 := by
  simp only [deriv_leading,exp_center,exp_double]
  ring

lemma second : deriv (deriv leading) center = 1/2 := by
  rw [deriv_leading]
  have h₁ := (hasDerivAt_id' center).neg.cexp.neg
  have h₂ := (((hasDerivAt_id' center).const_mul (-2)).cexp).const_mul 2
  refine (h₁.sub h₂).deriv.trans ?_
  simp only [Pi.neg_apply,exp_center,exp_double]
  ring

lemma tendsto_focus (v : ℂ) :
    Tendsto (fun p : ℝ × ℂ => focus p.1 p.2)
      ((atTop : Filter ℝ) ×ˢ 𝓝 v) (𝓝 center) := by
  have hl : Tendsto (@Prod.fst ℝ ℂ) (atTop ×ˢ 𝓝 v) atTop := tendsto_fst
  have hv : Tendsto (@Prod.snd ℝ ℂ) (atTop ×ˢ 𝓝 v) (𝓝 v) := tendsto_snd
  have hi : Tendsto (fun p : ℝ × ℂ => (p.1:ℂ)⁻¹) (atTop ×ˢ 𝓝 v) (𝓝 0) := by
    simpa only [Function.comp_def,ofReal_inv,ofReal_zero] using
      (tendsto_inv_atTop_zero.comp hl).ofReal
  simpa only [focus,div_eq_mul_inv,mul_zero,add_zero] using (hv.mul hi).const_add center

lemma focus_prod (v : ℂ) :
    Tendsto (fun p : ℝ × ℂ => (p.1,focus p.1 p.2))
      ((atTop : Filter ℝ) ×ˢ 𝓝 v) (atTop ×ˢ 𝓝 center) :=
  tendsto_fst.prodMk (tendsto_focus v)

/-- The divided difference gives the scaled displacement even when the increment vanishes. -/
lemma offset (ha : AnalyticAt ℂ G center) (v : ℂ) :
    Tendsto (fun p : ℝ × ℂ => (p.1:ℂ) * (G (focus p.1 p.2) - G center))
      ((atTop : Filter ℝ) ×ˢ 𝓝 v) (𝓝 (v * deriv G center)) := by
  have hv : Tendsto (@Prod.snd ℝ ℂ) (atTop ×ˢ 𝓝 v) (𝓝 v) := tendsto_snd
  have hh := hv.mul ((ha.dslope center).continuousAt.tendsto.comp (tendsto_focus v))
  rw [dslope_same] at hh
  apply hh.congr'
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0:ℝ))] with p hp
  simp only [Function.comp_apply,← sub_smul_dslope G center (focus p.1 p.2),smul_eq_mul]
  rw [← mul_assoc,show focus p.1 p.2 - center = p.2 / p.1 by
    rw [focus,add_sub_cancel_left],mul_div_cancel₀ _ (ofReal_ne_zero.mpr hp.ne')]

end Scale
end
end MayerRatios.Focal
