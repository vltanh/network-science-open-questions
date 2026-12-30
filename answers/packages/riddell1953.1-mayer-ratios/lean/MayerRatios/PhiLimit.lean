module

public import MayerRatios.Optimum
public import MayerRatios.Modulus

@[expose] public section

namespace MayerRatios

open Filter Topology
noncomputable section

namespace Variation.ProfileLimit

private lemma factor_upper {q w : ℝ} (hq : 0 < q) (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    responseFactor (q^3/2) w ≤ Real.exp (-((3/2-q)*q^2)) := by
  have hv : 1-w ∈ Set.Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hw.2,sub_lt_self _ hw.1⟩
  have hl := Optimum.log_gap hv
  rw [sub_sub_cancel] at hl
  have hc := Optimum.cubic hq hv.1
  have he : 2*(q^3/2)*w/(1-w) = q^3/(1-w)-q^3 := by
    have := hv.1
    field_simp
    ring
  rw [responseFactor,← Real.log_le_iff_le_exp (mul_pos hw.1 (Real.exp_pos _)),
    Real.log_mul hw.1.ne' (Real.exp_pos _).ne',Real.log_exp,he]
  linarith only [hl,hc]

private lemma factor_lower {q : ℝ} (hq : 0 < q) :
    Real.exp (-(3/2*q^2)) ≤ responseFactor (q^3/2) (1/(1+q)) := by
  have hp : 0 < 1+q := by positivity
  have he : 1-1/(1+q) = q/(1+q) := by field_simp; ring
  have ht : 2*(q^3/2)*(1/(1+q))/(1-1/(1+q)) = q^2 := by
    rw [he]
    field_simp
  rw [responseFactor,← Real.le_log_iff_exp_le (mul_pos (one_div_pos.mpr hp) (Real.exp_pos _)),
    Real.log_mul (one_div_pos.mpr hp).ne' (Real.exp_pos _).ne',Real.log_exp,ht,he,
    Real.log_div one_ne_zero hp.ne',Real.log_one]
  linarith only [Modulus.logarithm hq.le]

/-- The logarithmic loss is determined up to an error of at most a cubic term. -/
lemma enclosure {q : ℝ} (hq : 0 < q) :
    Real.exp (-(3/2*q^2)) ≤ responseProfile (q^3/2) ∧
      responseProfile (q^3/2) ≤ Real.exp (-((3/2-q)*q^2)) := by
  have hw : 1/(1+q) ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
  have hm := Set.mem_image_of_mem (responseFactor (q^3/2)) hw
  have hb : Real.exp (-((3/2-q)*q^2)) ∈
      upperBounds (responseFactor (q^3/2) '' Set.Ioo (0:ℝ) 1) := by
    rintro _ ⟨w,hw',rfl⟩
    exact factor_upper hq hw'
  exact ⟨(factor_lower hq).trans (le_csSup ⟨_,hb⟩ hm),csSup_le ⟨_,hm⟩ hb⟩

private lemma exp_gap {a : ℝ} (ha : 0 ≤ a) :
    a/(1+a) ≤ 1-Real.exp (-a) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) (inv_pos.mpr (Real.exp_pos a)).le
  rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at h
  rw [Real.exp_neg,div_le_iff₀ (by positivity)]
  linarith only [h]

lemma squeeze {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) :
    (3/2-q)/(1+(3/2-q)*q^2) ≤ (1-responseProfile (q^3/2))/q^2 ∧
      (1-responseProfile (q^3/2))/q^2 ≤ 3/2 := by
  obtain ⟨hl,hu⟩ := enclosure hq.1
  have hq₂ := pow_pos hq.1 2
  have ha : 0 ≤ (3/2-q)*q^2 := mul_nonneg (by linarith only [hq.2]) hq₂.le
  rw [le_div_iff₀ hq₂,div_le_iff₀ hq₂,div_mul_eq_mul_div]
  exact ⟨(exp_gap ha).trans (sub_le_sub_left hu _),by
    linarith only [hl,Real.add_one_le_exp (-(3/2*q^2))]⟩

end Variation.ProfileLimit

/-- Leading loss of radius as the relative change tends to zero from the right. -/
theorem profileLimit :
    Tendsto (fun q : ℝ => (1-responseProfile (q^3/2))/q^2) (𝓝[>] 0) (𝓝 (3/2)) := by
  let f := fun q : ℝ => (3/2-q)/(1+(3/2-q)*q^2)
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have h := hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  rw [show f 0 = 3/2 by norm_num [f]] at h
  have he : ∀ᶠ q : ℝ in 𝓝[>] 0, q ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hb := he.mono fun _ hq => Variation.ProfileLimit.squeeze hq
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (hb.mono fun _ hi => hi.1) (hb.mono fun _ hi => hi.2)

end
end MayerRatios
