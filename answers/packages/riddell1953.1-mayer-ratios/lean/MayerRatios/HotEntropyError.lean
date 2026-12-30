module

public import MayerRatios.Contact
public import MayerRatios.Positive

@[expose] public section

namespace MayerRatios.HotEntropy

open Filter Topology Packing
open scoped Classical
noncomputable section

variable {s t A γ : ℝ}

lemma log_two_gap : 0 < 3 * (Real.log 2 - 1/2) := by
  have h := Real.log_lt_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  rw [one_div,Real.log_inv] at h
  linarith

lemma scale_limit : Tendsto (fun x : ℝ => 3/(1-x)) (𝓝[<] 1) atTop := by
  have h : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have ht : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr hx
  simpa only [div_eq_mul_inv,Function.comp_def] using
    (tendsto_inv_nhdsGT_zero.comp h).const_mul_atTop (by norm_num : (0:ℝ) < 3)

lemma error_limit : Tendsto slopeError atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).tendsto_div_nhds_zero

private lemma ratio_floor {r : ℝ} (hr : 1/2 ≤ r) : 1/2 ≤ r^(1/20:ℝ) := by
  have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/2)
    (by norm_num) (by norm_num : (1/20:ℝ) ≤ 1)
  rw [Real.rpow_one] at h
  exact h.trans (Real.rpow_le_rpow (by norm_num) hr (by norm_num))

/-- The error on the upper half-line is controlled by its value at the reference scale. -/
lemma tail_error (ht : 2 ≤ t) (hl : 20 ≤ Real.log t) (hs : t/2 ≤ s) :
    slopeError s ^ 2 ≤ 4 * slopeError t ^ 2 := by
  have ht₀ : 0 < t := by linarith
  have hs₁ : 1 ≤ s := by linarith
  have hs₀ : 0 < s := by linarith
  have hr := ratio_floor (show 1/2 ≤ s/t by rw [le_div_iff₀ ht₀]; linarith)
  have ha := Real.log_le_sub_one_of_pos
    (Real.rpow_pos_of_pos (div_pos hs₀ ht₀) (1/20:ℝ))
  rw [Real.log_rpow (div_pos hs₀ ht₀), Real.log_div hs₀.ne' ht₀.ne'] at ha
  have hm := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)
  have hu : Real.log s ≤ 2 * Real.log t * (s/t)^(1/20:ℝ) := by
    linarith only [ha,hm,hr]
  rw [Real.div_rpow hs₀.le ht₀.le,← mul_div_assoc,
    le_div_iff₀ (Real.rpow_pos_of_pos ht₀ _)] at hu
  have hb : slopeError s ≤ 2 * slopeError t := by
    rw [slopeError,slopeError,← mul_div_assoc,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hs₀ _) (Real.rpow_pos_of_pos ht₀ _)]
    exact hu
  have he : 0 ≤ slopeError s := div_nonneg (Real.log_nonneg hs₁) (by positivity)
  exact (pow_le_pow_left₀ he hb 2).trans_eq (by ring)

lemma uniform_error (hA : 0 < A)
    (hp : ∀ᶠ t in atTop, |excess t - γ| ≤ A * slopeError t ^ 2) :
    ∀ᶠ t in atTop, (∀ s : ℝ, t/2 ≤ s → |excess s - γ| ≤ (4*A) * slopeError t ^ 2) ∧
      2 * ((4*A) * slopeError t ^ 2) ≤ 3 * (Real.log 2 - 1/2) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 hp
  have he : Tendsto (fun t => 2 * ((4*A) * slopeError t ^ 2)) atTop (𝓝 0) := by
    simpa using ((error_limit.pow 2).const_mul (4*A)).const_mul 2
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2*b),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 20),
    he.eventually (gt_mem_nhds log_two_gap)] with t ht ht' hl hsmall
  refine ⟨fun s hs => ?_,le_of_lt hsmall⟩
  refine (hb s (by linarith)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (tail_error ht hl hs) hA.le]

end
end MayerRatios.HotEntropy
