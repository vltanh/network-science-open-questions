module

public import MayerRatios.SlitDefs
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

namespace MayerRatios.Slit

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Complex

lemma arc_connected : IsPreconnected arc := by
  have hp := Real.pi_pos
  have hv (x : ℝ) : Continuous (vertical x) := by unfold vertical; fun_prop
  have hh : Continuous horizontal := by unfold horizontal vertical; fun_prop
  unfold arc
  refine IsPreconnected.union (horizontal (-2)) (Or.inr ⟨-2,by norm_num,rfl⟩)
    ⟨Real.pi,⟨by linarith,le_rfl⟩,rfl⟩ ?_
    (isPreconnected_Icc.image _ (hv _).continuousOn)
  exact IsPreconnected.union (horizontal 2) ⟨Real.pi,⟨hp.le,le_rfl⟩,rfl⟩
    ⟨2,by norm_num,rfl⟩ (isPreconnected_Icc.image _ (hv _).continuousOn)
    (isPreconnected_Icc.image _ hh.continuousOn)

lemma arc_start : (2 : ℂ) ∈ arc :=
  Or.inl (Or.inl ⟨0,⟨le_rfl,Real.pi_pos.le⟩,by simp [vertical]⟩)

lemma arc_bound {w : ℂ} (hw : w ∈ arc) : -2 ≤ w.re := by
  rcases hw with ((⟨y,_,rfl⟩ | ⟨x,hx,rfl⟩) | ⟨y,_,rfl⟩)
  · norm_num [vertical]
  · simpa [horizontal,vertical] using hx.1
  · simp [vertical]

lemma arc_shift {L : ℝ} (hL : 2 < L) {w : ℂ} (hw : w ∈ arc) : (L:ℂ)+w ≠ 0 := by
  intro h
  have he := congrArg Complex.re h
  simp only [add_re,ofReal_re,zero_re] at he
  linarith [arc_bound hw]

lemma analytic_tilt_of_ne {L : ℝ} {w : ℂ} (hn : (L:ℂ)+w ≠ 0) : AnalyticAt ℂ (tilt L) w := by
  have ha : AnalyticAt ℂ (fun x : ℂ => (L:ℂ) + x) w := analyticAt_const.fun_add analyticAt_id
  unfold tilt
  exact (analyticAt_const.fun_div ha hn).fun_mul
    ((ha.fun_neg.cexp'.fun_add (analyticAt_const.fun_mul ha).cexp').fun_sub
      (analyticAt_const.fun_mul ha).cexp')

lemma analytic_tilt {L : ℝ} (hL : 2 < L) : AnalyticOnNhd ℂ (tilt L) arc :=
  fun _ hw => analytic_tilt_of_ne (arc_shift hL hw)

lemma pos_scale {L : ℝ} (hL : 2 < L) : 0 < L*Real.exp (2*L)/3 :=
  div_pos (mul_pos (by linarith) (Real.exp_pos _)) (by norm_num)

lemma inverse_scale (L : ℝ) (w : ℂ) :
    inverseActivity L w = ((L*Real.exp (2*L)/3 : ℝ) : ℂ) / tilt L w := by
  rw [inverseActivity]
  push_cast
  rw [div_mul_eq_div_div]

lemma tilt_ne {z : ℂ} (hz : z.im < 0 ∨ 0 < z.re) : z ≠ 0 := by
  rintro rfl
  simp at hz

lemma in_domain {L : ℝ} (hL : 2 < L) {w : ℂ}
    (h : (tilt L w).im < 0 ∨ 0 < (tilt L w).re) : inverseActivity L w ∈ domain := by
  have hn := Complex.normSq_pos.mpr (tilt_ne h)
  have hp := pos_scale hL
  rw [inverse_scale]
  simp only [domain,Set.mem_ofPred_eq,div_re,div_im,ofReal_re,ofReal_im,zero_mul,
    zero_div,add_zero,zero_sub]
  rcases h with h|h
  · exact Or.inl (neg_pos.mpr (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hp h) hn))
  exact Or.inr (div_pos (mul_pos hp h) hn)

lemma inverse_cross {L : ℝ} (hL : 2 < L)
    (h : ∀ w ∈ arc, (tilt L w).im < 0 ∨ 0 < (tilt L w).re)
    (ht : (tilt L (vertical (-2) Real.pi)).im < 0)
    (hb : 0 < (tilt L (vertical (-2) (5*Real.pi/6))).im) :
    ∃ w ∈ arc, 0 < w.im ∧ ∃ t : ℝ, inverseActivity L w = (Real.exp t : ℂ) := by
  have hp := Real.pi_pos
  let s := Set.Icc (5*Real.pi/6) Real.pi
  have hs : Set.MapsTo (vertical (-2)) s arc := fun y hy => Or.inr ⟨y,hy,rfl⟩
  have hc : ContinuousOn (fun y => (tilt L (vertical (-2) y)).im) s := by
    have hv : Continuous (vertical (-2)) := by unfold vertical; fun_prop
    exact Complex.continuous_im.comp_continuousOn
      ((analytic_tilt hL).continuousOn.comp hv.continuousOn hs)
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc' (by linarith : 5*Real.pi/6 ≤ Real.pi) hc
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨ht.le,hb.le⟩)
  let w := vertical (-2) y
  have hw := hs hy
  have hu : 0 < (tilt L w).re := (h w hw).resolve_left fun hh => hh.ne he
  have ht' : tilt L w = ((tilt L w).re : ℂ) := Complex.ext rfl he
  have hv : 0 < w.im := by simp [w,vertical]; linarith [hy.1]
  refine ⟨w,hw,hv,Real.log (L*Real.exp (2*L)/3 / (tilt L w).re),?_⟩
  rw [inverse_scale,Real.exp_log (div_pos (pos_scale hL) hu),ht',← Complex.ofReal_div,ofReal_re]

lemma continue_inverse {L : ℝ} (hL : 2 < L)
    (h : ∀ w ∈ arc, (tilt L w).im < 0 ∨ 0 < (tilt L w).re)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F domain)
    (he : ∀ x : ℝ, 1 ≤ x → 3 * F (inverseActivity L x) = L + (x:ℂ)) :
    ∀ w ∈ arc, 3 * F (inverseActivity L w) = L + w := by
  let a (w : ℂ) := 3 * F (inverseActivity L w)
  let b (w : ℂ) := (L:ℂ) + w
  have ha : AnalyticOnNhd ℂ a arc := by
    intro w hw
    have hs := h w hw
    have hi : AnalyticAt ℂ (inverseActivity L) w := by
      unfold inverseActivity
      exact analyticAt_const.fun_div (analyticAt_const.fun_mul (analytic_tilt hL w hw))
        (mul_ne_zero (by norm_num) (tilt_ne hs))
    exact analyticAt_const.fun_mul ((hF _ (in_domain hL hs)).comp hi)
  have hb : AnalyticOnNhd ℂ b arc := fun _ _ => analyticAt_const.fun_add analyticAt_id
  have hc : Set.MapsTo Complex.ofReal (Set.Ico (1:ℝ) 2)
      ({w | a w = b w} \ {(2:ℂ)}) := by
    intro x hx
    exact ⟨he x hx.1,by change (x:ℂ) ≠ 2; exact_mod_cast hx.2.ne⟩
  have hd : (2:ℝ) ∈ closure (Set.Ico 1 2) := by rw [closure_Ico (by norm_num)]; norm_num
  have he' := hc.closure Complex.continuous_ofReal hd
  rw [ofReal_ofNat] at he'
  exact fun _ hw => ha.eqOn_of_preconnected_of_mem_closure hb arc_connected arc_start he' hw

lemma obstruct {L : ℝ} (hL : 2 < L)
    (h : ∀ w ∈ arc, (tilt L w).im < 0 ∨ 0 < (tilt L w).re)
    (ht : (tilt L (vertical (-2) Real.pi)).im < 0)
    (hb : 0 < (tilt L (vertical (-2) (5*Real.pi/6))).im)
    {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F domain) (hr : ∀ t : ℝ, (F (Real.exp t)).im = 0)
    (he : ∀ x : ℝ, 1 ≤ x → 3 * F (inverseActivity L x) = L + (x:ℂ)) : False := by
  obtain ⟨w,hw,hp,t,hi⟩ := inverse_cross hL h ht hb
  have h' := continue_inverse hL h hF he w hw
  rw [hi] at h'
  have hg := congrArg Complex.im h'
  rw [mul_im,hr] at hg
  norm_num at hg
  exact hp.ne hg

end
end MayerRatios.Slit
