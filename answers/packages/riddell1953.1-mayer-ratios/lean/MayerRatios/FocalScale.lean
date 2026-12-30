module

public import MayerRatios.FocalScaleFacts

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

variable {F : ℝ → ℂ → ℂ} {G : ℂ → ℂ}

theorem Converges.derivative (h : Converges F G) :
    Converges (fun L => deriv (F L)) (deriv G) := by
  refine ⟨h.entire.deriv,fun z => (h.regular z).mono fun _ ha => ha.deriv,?_⟩
  intro z
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hb := Scale.uniform h (isCompact_closedBall z 2) (half_pos he)
  have hg := h.entire.deriv.continuous.tendsto z
  filter_upwards [tendsto_fst.eventually hb,tendsto_snd.eventually (ball_mem_nhds z zero_lt_one),
    tendsto_snd.eventually (Metric.tendsto_nhds.mp hg _ (half_pos he))] with p hp hw hd
  have h₁ := Scale.derivative_bound h (mem_ball.mp hw) hp
  exact (dist_triangle _ (deriv G p.2) _).trans_lt
    ((add_lt_add_of_le_of_lt h₁ hd).trans_eq (add_halves ε))

theorem expansion_converges :
    Converges (fun L w => (L:ℂ) * (tilt L w - leading w)) Slit.correction := by
  refine ⟨by unfold Slit.correction; fun_prop,?_,Slit.expansion⟩
  intro w
  filter_upwards [Scale.tilt_regular w] with p hp
  exact analyticAt_const.fun_mul
    ((Slit.analytic_tilt_of_ne hp).fun_sub (Scale.leading_entire.analyticAt _))

theorem value_center : leading center = (-1/4:ℂ) := by
  rw [leading,Scale.exp_center,Scale.exp_double]
  ring

theorem scaled_limit : Converges scaled model := by
  refine ⟨by unfold model; fun_prop,?_,?_⟩
  · intro v
    filter_upwards [(Scale.focus_prod v).eventually (Scale.tilt_regular center),
      tendsto_fst.eventually (eventually_gt_atTop (0:ℝ))] with p hp hL
    have ha : AnalyticAt ℂ (focus p.1) p.2 :=
      analyticAt_const.fun_add (analyticAt_id.fun_div analyticAt_const (ofReal_ne_zero.mpr hL.ne'))
    exact analyticAt_const.fun_mul ((Slit.analytic_tilt_of_ne hp).deriv.comp ha)
  intro v
  have h₁ := Scale.offset (Scale.leading_entire.deriv.analyticAt center) v
  rw [Scale.first,Scale.second] at h₁
  have h₂ := (expansion_converges.derivative.limit center).comp (Scale.focus_prod v)
  unfold model
  rw [div_eq_mul_one_div]
  apply (h₁.add h₂).congr'
  filter_upwards [(Scale.focus_prod v).eventually (Scale.tilt_regular center)] with p hp
  have he := (Slit.analytic_tilt_of_ne hp).differentiableAt
  have hb := Scale.leading_entire (focus p.1 p.2)
  simp only [Function.comp_apply,scaled,sub_zero]
  rw [deriv_const_mul _ (he.fun_sub hb),deriv_fun_sub he hb]
  ring

theorem height_limit (v : ℂ) :
    Tendsto (fun p : ℝ × ℂ =>
      (p.1:ℂ) * (tilt p.1 (focus p.1 p.2) - leading center))
        ((atTop : Filter ℝ) ×ˢ 𝓝 v) (𝓝 (Slit.correction center)) := by
  have h₁ := Scale.offset (Scale.leading_entire.analyticAt center) v
  rw [Scale.first,mul_zero] at h₁
  have h₂ := (expansion_converges.limit center).comp (Scale.focus_prod v)
  have h := h₁.add h₂
  rw [zero_add] at h
  refine h.congr' (.of_forall fun p => ?_)
  simp only [Function.comp_apply]
  ring

end
end MayerRatios.Focal
