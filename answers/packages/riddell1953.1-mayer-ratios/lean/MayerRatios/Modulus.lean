module

public import MayerRatios.FlowExtreme

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Variation.Modulus

private lemma logarithm {q : ℝ} (hq : 0 ≤ q) :
    Real.log (1+q) - q/(1+q) ≤ q^2/2 := by
  let F := fun x : ℝ => Real.log (1+x) - x/(1+x) - x^2/2
  have hm : AntitoneOn F (Set.Ico 0 (q+1)) := by
    refine Negative.decreasing _ ?_
    intro x hx
    have hp : 0 < 1+x := add_pos_of_pos_of_nonneg zero_lt_one hx.1
    have h₁ := hasDerivAt_id' x
    have h₂ := h₁.const_add 1
    refine ⟨_,?_,((h₂.log hp.ne').sub (h₁.div h₂ hp.ne')).sub ((h₁.pow 2).div_const 2)⟩
    norm_num only [Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one,one_mul]
    field_simp
    nlinarith only [sq_nonneg x,pow_nonneg hx.1 3]
  have h₀ : F 0 = 0 := by simp [F]
  exact sub_nonpos.mp ((hm ⟨le_rfl,by linarith⟩ ⟨hq,by linarith⟩ hq).trans_eq h₀)

variable {d : ℕ} {f g : Space d → ℝ}

lemma twice_positive (hf : Repulsive f) (hg : Repulsive g) (hm : mass g = mass f) :
    2 * (∫ x, max (g x - f x) 0) = ∫ x, |g x - f x| := by
  have h (a : ℝ) : 2 * max a 0 = a + |a| := by
    rcases le_total 0 a with hp|hp
    · rw [max_eq_left hp,abs_of_nonneg hp,two_mul]
    · rw [max_eq_right hp,abs_of_nonpos hp,add_neg_cancel,mul_zero]
  have hi : Integrable (fun x => g x - f x) volume := hg.integrable.sub hf.integrable
  rw [← integral_const_mul]
  simp_rw [h]
  rw [integral_add hi hi.abs,integral_sub hg.integrable hf.integrable]
  unfold mass at hm
  rw [hm,sub_self,zero_add]

private lemma one_side (hd : 0 < d) (hf : Repulsive f) (hg : Repulsive g)
    (hm : mass g = mass f) {q : ℝ} (hq : 0 < q)
    (h : (∫ x, |g x - f x|) ≤ q^3 * mass f) :
    Real.log (radius f) - Real.log (radius g) ≤ (3/2:ℝ)*q^2 := by
  let H := ∫ x, max (g x - f x) 0
  have hH : 2*H ≤ q^3 * mass f := (twice_positive hf hg hm).trans_le h
  have hp : 0 < mass f := hf.pos
  have hr := radius_pos hf
  have hw : 1/(1+q) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have hb : 2*(H/mass f)*(1/(1+q))/(1-1/(1+q)) ≤ q^2 := by
    rw [show 1-1/(1+q) = q/(1+q) by field_simp; ring]
    field_simp
    linarith only [hH]
  have he := radiusChange hd hf hg _ hw
  have hx := Real.log_le_log (mul_pos (mul_pos hr hw.1) (Real.exp_pos _)) he
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
    Real.log_mul hr.ne' hw.1.ne',Real.log_div one_ne_zero (by positivity),Real.log_one] at hx
  have hc : q/(1+q) = 1-1/(1+q) := by field_simp; ring
  have hl := logarithm hq.le
  rw [hc] at hl
  linarith only [hx,hl,hb]

lemma positive_scale (hd : 0 < d) (hf : Repulsive f) (hg : Repulsive g)
    (hm : mass g = mass f) {q : ℝ} (hq : 0 < q)
    (h : (∫ x, |g x - f x|) ≤ q^3 * mass f) :
    |Real.log (radius g) - Real.log (radius f)| ≤ (3/2:ℝ)*q^2 := by
  rw [abs_le]
  constructor
  · rw [neg_le,neg_sub]
    exact one_side hd hf hg hm hq h
  apply one_side hd hg hf hm.symm hq
  rw [hm]
  simpa only [abs_sub_comm (f _) (g _)] using h

end Variation.Modulus

/-- Uniform modulus of the logarithmic activity radius on a fixed mass class. -/
theorem holderRadius {d : ℕ} (hd : 0 < d) {f g : Space d → ℝ}
    (hf : Repulsive f) (hg : Repulsive g) (hm : mass g = mass f)
    {q : ℝ} (hq : 0 ≤ q) (h : (∫ x, |g x - f x|) ≤ q^3 * mass f) :
    |Real.log (radius g) - Real.log (radius f)| ≤ (3/2:ℝ)*q^2 := by
  have hc : Continuous (fun x : ℝ => (3/2:ℝ)*x^2) := by fun_prop
  refine ge_of_tendsto (x := 𝓝[>] q) ((hc.tendsto q).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hqx : q < x := hx
  exact Variation.Modulus.positive_scale hd hf hg hm (hq.trans_lt hqx)
    (h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hqx.le 3) hf.pos.le))

end
end MayerRatios
