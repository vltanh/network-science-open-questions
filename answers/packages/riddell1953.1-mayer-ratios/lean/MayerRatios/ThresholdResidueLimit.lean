module

public import MayerRatios.ThresholdResidueChart

@[expose] public section

namespace MayerRatios.Threshold.Residue

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {a z P M : ℝ} {G : ℂ → ℂ} {s : ℂ} {u D : ℝ → ℝ}

/-- The upper path in complex coordinates. -/
def path (u : ℝ → ℝ) (y : ℝ) : ℂ := u y + y*Complex.I

@[simp] lemma path_re (u : ℝ → ℝ) (y : ℝ) : (path u y).re = u y := by simp [path]
@[simp] lemma path_im (u : ℝ → ℝ) (y : ℝ) : (path u y).im = y := by simp [path]

private lemma left_bound (hg : Transform a G) (hp : Pole G z P M)
    (hz : s.re < -z) (hP : s.re < -P) :
    ‖regular G z P s‖ ≤ 1 / (-s.re-z) + ‖coefficient G z P‖ / (-s.re-P) := by
  have hne : s ≠ -(P:ℂ) := by
    intro h
    simp [h] at hP
  have hle : ‖G s‖ ≤ 1 := by
    have hs := hz.le.trans (neg_nonpos.mpr hp.pos.le)
    exact (hg.decay s hs).trans (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      hg.pos.le hs))
  have hn : -s.re ≤ ‖s‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm s)
  have hd : -s.re-z ≤ ‖denominator G z s‖ := by
    have h₁ := norm_sub_norm_le s (-(z:ℂ)*G s)
    rw [neg_mul,sub_neg_eq_add,norm_neg,norm_mul,Complex.norm_of_nonneg hp.pos.le] at h₁
    unfold denominator
    linarith only [hn,h₁,mul_le_mul_of_nonneg_left hle hp.pos.le]
  have h₂ : -s.re-P ≤ ‖s+P‖ := by
    have hh := norm_sub_norm_le s (-(P:ℂ))
    rw [sub_neg_eq_add,norm_neg,Complex.norm_of_nonneg hp.pressure.le] at hh
    linarith
  rw [regular_eq hg hp hne]
  apply (norm_sub_le _ _).trans
  rw [norm_div,norm_div]
  exact add_le_add
    (div_le_div₀ zero_le_one hle (by linarith) hd)
    (div_le_div₀ (norm_nonneg _) le_rfl (by linarith) h₂)

private lemma left_tends (hc : Arc a G u D) (b : ℝ) :
    Tendsto (fun y => -u y-b) (𝓝[<] (Real.pi/a)) atTop := by
  refine tendsto_atTop.mpr fun c => ?_
  filter_upwards [hc.limit.eventually (eventually_le_atBot (-c-b))] with y hy
  linarith

private lemma vertical_decay (hg : Transform a G) (hp : Pole G z P M) (hc : Arc a G u D) :
    Tendsto (fun y => vertical G z P (path u y)) (𝓝[<] (Real.pi/a)) (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (left_tends hc z)
  have h₂ := (tendsto_const_nhds (x := ‖coefficient G z P‖)).div_atTop (left_tends hc P)
  have hy : Tendsto (fun y : ℝ => y) (𝓝[<] (Real.pi/a)) (𝓝 (Real.pi/a)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := (h₁.add h₂).mul hy.abs
  rw [zero_add,zero_mul] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [hc.limit.eventually (eventually_lt_atBot (-z)),
    hc.limit.eventually (eventually_lt_atBot (-P))] with y hz hP
  rw [vertical,path_re,path_im,norm_mul,Complex.norm_I,one_mul]
  rw [show |y| = |y-0| by simp]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t _
  simpa using left_bound (s := (u y:ℂ) + t*Complex.I) hg hp
    (by simpa using hz) (by simpa using hP)

private lemma argument_limit (hg : Transform a G) (hc : Arc a G u D) (P : ℝ) :
    Tendsto (fun y => (path u y + P).arg) (𝓝[<] (Real.pi/a)) (𝓝 Real.pi) := by
  have hπ : 0 < Real.pi/a := div_pos Real.pi_pos hg.pos
  have hn : Tendsto (fun y => ‖path u y + P‖) (𝓝[<] (Real.pi/a)) atTop := by
    refine tendsto_atTop_mono (fun y => ?_) (left_tends hc P)
    have h := (neg_le_abs _).trans (Complex.abs_re_le_norm (path u y + P))
    rw [Complex.add_re,path_re,Complex.ofReal_re] at h
    linarith only [h]
  have hy : Tendsto (fun y : ℝ => y) (𝓝[<] (Real.pi/a)) (𝓝 (Real.pi/a)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := ((Real.continuous_arcsin.tendsto _).comp (hy.neg.div_atTop hn)).add_const Real.pi
  rw [Real.arcsin_zero,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hc.limit.eventually (eventually_lt_atBot (-P)),
    hy.eventually (eventually_gt_nhds hπ)] with y hP hy'
  have hre : (path u y + P).re < 0 := by simp; linarith
  have him : 0 ≤ (path u y + P).im := by simpa using hy'.le
  rw [Complex.arg_of_re_neg_of_im_nonneg hre him]
  simp

lemma phase_limit (hg : Transform a G) (hp : Pole G z P M) (hc : Arc a G u D) :
    Tendsto (fun y => phase G z P (path u y)) (𝓝[<] (Real.pi/a))
      (𝓝 (Real.pi*(coefficient G z P).re)) := by
  have h₁ := (Complex.continuous_im.tendsto _).comp (vertical_decay hg hp hc)
  have h₂ := (argument_limit hg hc P).const_mul (coefficient G z P).re
  rw [mul_comm]
  simpa only [phase,Function.comp_apply,Complex.zero_im,zero_add] using h₁.add h₂

end
end MayerRatios.Threshold.Residue
