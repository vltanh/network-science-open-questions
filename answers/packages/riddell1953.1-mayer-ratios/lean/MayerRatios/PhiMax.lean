module

public import MayerRatios.Defs

@[expose] public section

namespace MayerRatios

private lemma stationary_point {τ : ℝ} (ht : 0 < τ) :
    ∃ w ∈ Set.Ioo (0:ℝ) 1, (1-w)^3 = 2*τ*w := by
  let F := fun x : ℝ => 2*τ*x - (1-x)^3
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨w,hw,h⟩ := intermediate_value_Ioo zero_le_one hc.continuousOn
    (show (0:ℝ) ∈ Set.Ioo (F 0) (F 1) from ⟨by norm_num [F], by simpa [F] using ht⟩)
  exact ⟨w,hw,(sub_eq_zero.mp h).symm⟩

/-- The tangent bound for the logarithm leaves a strictly positive quadratic gap. -/
private lemma stationary_maximum {τ w v : ℝ} (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (he : (1-w)^3 = 2*τ*w) (hv : v ∈ Set.Ioo (0:ℝ) 1) (hne : v ≠ w) :
    responseFactor τ v < responseFactor τ w := by
  have hw₀ := hw.1
  have hw₁ := sub_pos.mpr hw.2
  have hv₁ := sub_pos.mpr hv.2
  have hx : 2*τ = (1-w)^3 / w := (eq_div_iff hw₀.ne').mpr he.symm
  have hq : 0 < (v-w)^2 * (1-w) / (w*(1-v)) :=
    div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) hw₁) (mul_pos hw₀ hv₁)
  have hg : (1-w-2*τ*w/(1-w)) - (1-v-2*τ*v/(1-v)) - (v/w-1) =
      (v-w)^2 * (1-w) / (w*(1-v)) := by
    rw [hx]
    field_simp
    ring
  have hl := Real.log_le_sub_one_of_pos (div_pos hv.1 hw₀)
  rw [Real.log_div hv.1.ne' hw₀.ne'] at hl
  unfold responseFactor
  rw [← Real.log_lt_log_iff (mul_pos hv.1 (Real.exp_pos _)) (mul_pos hw₀ (Real.exp_pos _)),
    Real.log_mul hv.1.ne' (Real.exp_pos _).ne',Real.log_mul hw₀.ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_exp]
  linarith only [hl,hg,hq]

/-- The unique maximizer is characterized by the stationarity equation. -/
theorem maximumProfile {τ : ℝ} (ht : 0 < τ) :
    ∃ w ∈ Set.Ioo (0:ℝ) 1, (1-w)^3 = 2*τ*w ∧
      responseFactor τ w = responseProfile τ ∧
      ∀ v ∈ Set.Ioo (0:ℝ) 1, v ≠ w → responseFactor τ v < responseFactor τ w := by
  obtain ⟨w,hw,he⟩ := stationary_point ht
  refine ⟨w,hw,he,?_,fun _ hv hne => stationary_maximum hw he hv hne⟩
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨w,hw,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  by_cases h : v = w
  · exact (congrArg (responseFactor τ) h).le
  exact (stationary_maximum hw he hv h).le

end MayerRatios
