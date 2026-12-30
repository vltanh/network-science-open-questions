module

public import MayerRatios.FocalLocal
public import MayerRatios.FocalScale

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

private lemma tilt_lower {K : Set ℂ} (hc : IsCompact K) :
    ∀ᶠ L : ℝ in atTop, ∀ t ∈ K, (tilt L (focus L t)).im < 0 ∧
      (L:ℂ) + focus L t ≠ 0 := by
  apply compact_path hc
  intro v _
  have hn : (Slit.correction center).im < 0 := top_correction _
  have hd := ((continuous_im.tendsto _).comp (height_limit v)).eventually
    (eventually_lt_nhds hn)
  filter_upwards [hd,tendsto_fst.eventually (eventually_gt_atTop (0:ℝ))] with p h hp _
  have hi : (leading center).im = 0 := by rw [value_center]; norm_num [div_re,div_im]
  simp only [Function.comp_apply, mul_im, ofReal_im, ofReal_re, zero_mul, add_zero, sub_im,
    hi, sub_zero] at h
  have hx := neg_of_mul_neg_right h hp.le
  refine ⟨hx,fun he => ?_⟩
  exact (tilt_ne (.inl hx)) (by simp [tilt, he])

theorem simple_tilt : ∀ᶠ L : ℝ in atTop,
    ∃ v : ℂ, deriv (tilt L) (focus L v) = 0 ∧ deriv (deriv (tilt L)) (focus L v) ≠ 0 ∧
      ∀ t ∈ segment ℝ (0:ℂ) v, (tilt L (focus L t)).im < 0 ∧
        (L:ℂ) + focus L t ≠ 0 := by
  obtain ⟨r, ε, hr, hε, hs, hz⟩ := simpleStable
    (G := model) (c := seed) (scaled_limit.entire.analyticAt _)
      (by unfold model seed; ring) (by
        have d := ((hasDerivAt_id' seed).div_const (2:ℂ)).add_const (deriv Slit.correction center)
        rw [show deriv model seed = 1/2 from d.deriv]
        norm_num) (ball_mem_nhds _ zero_lt_one)
  have hc := isCompact_closedBall seed r
  have hap := Scale.uniform scaled_limit hc hε
  have hseg := tilt_lower (isCompact_closedBall (0:ℂ) (‖seed‖ + 1))
  filter_upwards [hap, hseg, eventually_gt_atTop (0:ℝ)] with L hL ht hl
  obtain ⟨v, hv, hv₀, hv₁⟩ := hz (scaled L) (fun z h => (hL z h).1) (fun z h => (hL z h).2)
  have hvb : v ∈ closedBall (0:ℂ) (‖seed‖ + 1) := by
    have hd := mem_ball.mp (hs hv)
    rw [mem_closedBall]
    linarith [dist_triangle v seed 0, dist_zero_right seed]
  have hseg' := (convex_closedBall (0:ℂ) (‖seed‖ + 1)).segment_subset
    (mem_closedBall_self (by positivity)) hvb
  have hcL := ofReal_ne_zero.mpr hl.ne'
  refine ⟨v, (mul_eq_zero.mp hv₀).resolve_left hcL, ?_, fun z h => ht z (hseg' h)⟩
  have ha := (analytic_tilt_of_ne (ht v hvb).2).deriv.differentiableAt
  have df : HasDerivAt (focus L) (1 / (L:ℂ)) v :=
    ((hasDerivAt_id' v).div_const (L:ℂ)).const_add center
  have d := (ha.hasDerivAt.comp v df).const_mul (L:ℂ)
  intro hn
  apply hv₁
  exact d.deriv.trans (by simp [hn])

theorem map_critical {L : ℝ} {w : ℂ} (hL : 2 < L)
    (hx : (L:ℂ) + w ≠ 0) (hn : tilt L w ≠ 0)
    (h : deriv (tilt L) w = 0) (hd : deriv (deriv (tilt L)) w ≠ 0) :
    deriv (change (opening L)) (point L w) = 0 ∧
      deriv (deriv (change (opening L))) (point L w) ≠ 0 := by
  let T := tilt L
  let A := change (opening L)
  let p := point L
  let k := ((L * Real.exp (2*L) / 3 : ℝ) : ℂ)
  have hk : k ≠ 0 := ofReal_ne_zero.mpr (pos_scale hL).ne'
  have ht : AnalyticAt ℂ T w := analytic_tilt_of_ne hx
  have ha : AnalyticAt ℂ A (p w) :=
    analyticAt_id.fun_div (analytic_factor _ _) (activity_of_ne hL hx hn).1
  have hp (z : ℂ) : HasDerivAt p (1/3) z :=
    ((hasDerivAt_id' z).const_add (L:ℂ)).div_const 3
  have hm : (fun z => T z * A (p z)) =ᶠ[𝓝 w] (fun _ => k) := by
    have hc : Continuous (fun z : ℂ => (L:ℂ) + z) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne hx, ht.continuousAt.eventually_ne hn]
      with z h₁ h₂
    change T z * change (opening L) (point L z) = k
    rw [(activity_of_ne hL h₁ h₂).2, inverse_scale]
    exact mul_div_cancel₀ _ h₂
  have hv : A (p w) ≠ 0 := right_ne_zero_of_mul (hm.eq_of_nhds.symm ▸ hk :
    T w * A (p w) ≠ 0)
  let Q := fun z => deriv T z * A (p z) + T z * (deriv A (p z) * (1/3))
  have hq : Q =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [ht.eventually_analyticAt, (hp w).continuousAt.eventually ha.eventually_analyticAt,
      hm.eventuallyEq_nhds] with z h₁ h₂ h₃
    have d := h₁.differentiableAt.hasDerivAt.mul
      (h₂.differentiableAt.hasDerivAt.comp z (hp z))
    exact d.unique ((hasDerivAt_const z k).congr_of_eventuallyEq h₃)
  have hA : deriv A (p w) = 0 := by
    have hg := hq.eq_of_nhds
    have h' : deriv T w = 0 := h
    simp only [Q, h', zero_mul, zero_add] at hg
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left hn)).resolve_right (by norm_num)
  refine ⟨hA, fun h₂ => ?_⟩
  have dt := ht.differentiableAt.hasDerivAt
  have da := ha.differentiableAt.hasDerivAt.comp w (hp w)
  have dd := ha.deriv.differentiableAt.hasDerivAt.comp w (hp w)
  have d := (ht.deriv.differentiableAt.hasDerivAt.mul da).add (dt.mul (dd.mul_const (1/3)))
  have h₃ := d.unique ((hasDerivAt_const w (0:ℂ)).congr_of_eventuallyEq hq)
  change deriv (deriv A) (p w) = 0 at h₂
  change deriv T w = 0 at h
  simp [Function.comp_apply, h, h₂, hA, show deriv (deriv T) w ≠ 0 from hd, hv] at h₃

end
end MayerRatios.Focal
