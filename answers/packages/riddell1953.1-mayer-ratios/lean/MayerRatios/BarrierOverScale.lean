module

public import MayerRatios.BarrierOverPhase

@[expose] public section

namespace MayerRatios.Barrier.Over

open Filter Topology Finset MeasureTheory Complex Metric
open scoped Classical ComplexConjugate
noncomputable section

/-- The real pressure at which the two Boltzmann contributions balance. -/
def level (h p : ℝ) := Real.log ((1-p)/p)/h

lemma level_tendsto {h : ℝ} (hh : 0 < h) : Tendsto (level h) (𝓝[>] (0:ℝ)) atTop := by
  have hp : Tendsto (fun p : ℝ => 1-p) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      ((show Continuous (fun p : ℝ => 1-p) by fun_prop).tendsto 0)
  have ht : Tendsto (fun p : ℝ => (1-p)/p) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using hp.pos_mul_atTop one_pos tendsto_inv_nhdsGT_zero
  exact (Real.tendsto_log_atTop.comp ht).atTop_div_const hh

lemma balance {h p : ℝ} (hh : 0 < h) (hp : 0 < p) (hp' : p < 1) :
    (1-(p:ℂ)) * exp (-(h:ℂ) * (level h p:ℂ)) = p := by
  have ht : Real.exp (h * level h p) = (1-p)/p := by
    rw [level,mul_div_cancel₀ _ hh.ne',Real.exp_log (by positivity)]
  have he := congrArg Complex.ofReal ht
  rw [ofReal_exp,ofReal_mul,ofReal_div,ofReal_sub,ofReal_one] at he
  rw [neg_mul,exp_neg,he]
  have h₀ := Complex.ofReal_ne_zero.mpr hp.ne'
  have h₁ : 1-(p:ℂ) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]
    exact sub_ne_zero.mpr hp'.ne'
  field_simp

lemma scaled_B {h p X : ℝ} (hb : (1-(p:ℂ)) * exp (-(h:ℂ) * (X:ℂ)) = p) (w : ℂ) :
    B h p ((X:ℂ)+w) = (p:ℂ) * exp (-(X:ℂ)) * D h w := by
  have he : -(1+(h:ℂ))*((X:ℂ)+w) =
      -(h:ℂ)*(X:ℂ) + (-(X:ℂ) + -(1+(h:ℂ))*w) := by ring
  rw [B,D,he,exp_add,← mul_assoc (1-(p:ℂ)),hb,exp_add,
    show -((X:ℂ)+w) = -(X:ℂ) + -w by ring,exp_add]
  ring

lemma root {h p X M : ℝ} (hx : X ≠ 0)
    (hb : (1-(p:ℂ)) * exp (-(h:ℂ) * (X:ℂ)) = p)
    (hm : (M:ℂ) * (p * exp (-(X:ℂ))) = X)
    {w ξ : ℂ} (hd : D h w ≠ 0) (hg : g h (X:ℂ)⁻¹ w = ξ) :
    H h p ((M:ℂ)*ξ) ((X:ℂ)+w) = 0 := by
  have hs : ξ * D h w = 1 + (X:ℂ)⁻¹*w := (div_eq_iff hd).mp hg |>.symm
  rw [H, scaled_B hb]
  have hx' := Complex.ofReal_ne_zero.mpr hx
  rw [mul_mul_mul_comm,hm,hs,mul_add,mul_one,← mul_assoc,mul_inv_cancel₀ hx',one_mul,sub_self]

lemma scaled_mem {M r : ℝ} (hM : 0 < M) (z : ℂ) :
    (M:ℂ)*z ∈ ball ((M*(1/2:ℝ):ℝ):ℂ) (M*r) ↔ z ∈ ball (1/2 : ℂ) r := by
  rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, ofReal_mul, ofReal_div, ofReal_one,
    ofReal_ofNat, ← mul_sub, norm_mul, Complex.norm_of_nonneg hM.le, mul_lt_mul_iff_right₀ hM]

lemma unscaled_mem {M r : ℝ} (hM : 0 < M) {z : ℂ}
    (hz : z ∈ ball ((M*(1/2:ℝ):ℝ):ℂ) (M*r)) : z / M ∈ ball (1/2 : ℂ) r := by
  rw [← scaled_mem hM, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hM.ne')]
  exact hz

def lift (X M : ℝ) (W : ℂ × ℂ → ℂ) (z : ℂ) := (X:ℂ) + W ((X:ℂ)⁻¹,z/M)

lemma lift_analytic {h X M r : ℝ} {W : ℂ × ℂ → ℂ} (hM : 0 < M)
    (hB : ∀ z ∈ ball (1/2 : ℂ) r, Branch h W ((X:ℂ)⁻¹,z)) :
    AnalyticOnNhd ℂ (lift X M W) (ball ((M*(1/2:ℝ):ℝ):ℂ) (M*r)) := by
  intro z hz
  have ha := (hB _ (unscaled_mem hM hz)).1
  have hi : AnalyticAt ℂ (fun u : ℂ => ((X:ℂ)⁻¹,u/M)) z :=
    analyticAt_const.prod (analyticAt_id.fun_div analyticAt_const (ofReal_ne_zero.mpr hM.ne'))
  exact analyticAt_const.fun_add (ha.comp (x := z) (f := fun u : ℂ => ((X:ℂ)⁻¹,u/M)) hi)

lemma lift_real {h p X M r : ℝ} {W : ℂ × ℂ → ℂ} (hx : 1 < X) (hM : 0 < M)
    (hb : (1-(p:ℂ)) * exp (-(h:ℂ) * (X:ℂ)) = p)
    (hm : (M:ℂ) * (p * exp (-(X:ℂ))) = X)
    (hB : ∀ z ∈ ball (1/2 : ℂ) r, Branch h W ((X:ℂ)⁻¹,z))
    (x : ℝ) (hx' : (x:ℂ) ∈ ball ((M*(1/2:ℝ):ℝ):ℂ) (M*r)) :
    (lift X M W x).im = 0 ∧ 0 < (lift X M W x).re ∧ H h p x (lift X M W x) = 0 := by
  obtain ⟨_,hn,hd,hg,hr⟩ := hB _ (unscaled_mem hM hx')
  have ht := hr (by simp) (by simp [Complex.div_im])
  unfold lift
  refine ⟨by rw [add_im,ofReal_im,ht,zero_add],?_,?_⟩
  · rw [add_re,ofReal_re]
    have hu := (Complex.abs_re_le_norm _).trans_lt hn
    linarith only [hx,(abs_lt.mp hu).1]
  · have hroot := root (zero_lt_one.trans hx).ne' hb hm hd hg
    dsimp only at hroot
    rwa [mul_div_cancel₀ _ (ofReal_ne_zero.mpr hM.ne')] at hroot

lemma lift_competitor {h p X M r : ℝ} {W : ℂ × ℂ → ℂ} (hx : 1 < X) (hM : 0 < M)
    (hb : (1-(p:ℂ)) * exp (-(h:ℂ) * (X:ℂ)) = p)
    (hm : (M:ℂ) * (p * exp (-(X:ℂ))) = X)
    {w : ℂ} (hw : w.re = 0) (hd : D h w ≠ 0)
    (hξ : g h (X:ℂ)⁻¹ w ∈ ball (1/2 : ℂ) r)
    (hneg : (W ((X:ℂ)⁻¹,g h (X:ℂ)⁻¹ w)).re < 0) :
    ∃ z ∈ ball ((M*(1/2:ℝ):ℝ):ℂ) (M*r), ∃ s : ℂ, H h p z s = 0 ∧ (lift X M W z).re < s.re := by
  refine ⟨_, (scaled_mem hM _).mpr hξ, (X:ℂ)+w, root (zero_lt_one.trans hx).ne' hb hm hd rfl, ?_⟩
  rw [lift,mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hM.ne'),add_re,add_re,hw]
  exact add_lt_add_right hneg _

lemma scale_eq {X p : ℝ} (hp : 0 < p) :
    ((X * Real.exp X / p : ℝ):ℂ) * (p * exp (-(X:ℂ))) = X := by
  have hp' := ofReal_ne_zero.mpr hp.ne'
  rw [ofReal_div,ofReal_mul,ofReal_exp,exp_neg]
  field_simp [exp_ne_zero]

end
end MayerRatios.Barrier.Over
