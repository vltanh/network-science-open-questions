module

public import MayerRatios.SlitDefs
public import Mathlib.Analysis.Calculus.DSlope

@[expose] public section

namespace MayerRatios.Slit

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Complex

namespace Expansion

def divisor (L : ℝ) (w : ℂ) := 1 + w / (L:ℂ)

/-- The signed argument of the exponential for the short interval. -/
def small (L : ℝ) (w : ℂ) := -(exp (-(L:ℂ)) * divisor L w)

/-- The analytic remainder at the origin after removing the constant and linear terms. -/
def remainder := dslope (dslope exp 0) 0

lemma remainder_continuous : ContinuousAt remainder 0 :=
  ((analyticAt_cexp.dslope 0).dslope 0).continuousAt

lemma exp_first (v : ℂ) : exp v = 1 + v * dslope exp 0 v := by
  have h := sub_smul_dslope exp 0 v
  rw [sub_zero, smul_eq_mul, exp_zero] at h
  rw [h]
  ring

lemma exp_second (v : ℂ) : dslope exp 0 v - 1 = v * remainder v := by
  simpa only [remainder, sub_zero, smul_eq_mul, dslope_same, Complex.deriv_exp,
    exp_zero] using (sub_smul_dslope (dslope exp 0) 0 v).symm

lemma divisor_mul {L : ℝ} (hL : (L:ℂ) ≠ 0) (w : ℂ) :
    (L:ℂ) * divisor L w = (L:ℂ) + w := by
  unfold divisor
  field_simp

lemma split_exponent {L : ℝ} (hL : (L:ℂ) ≠ 0) (w : ℂ) :
    -(opening L : ℂ) / 3 * (L+w) = -(L+w) + small L w := by
  unfold opening small divisor
  rw [ofReal_mul, ofReal_ofNat, ofReal_add, ofReal_one, ofReal_div, ofReal_exp, ofReal_neg]
  field_simp
  ring

lemma numerator {L : ℝ} (hL : (L:ℂ) ≠ 0) (w : ℂ) :
    exp (2*L) * (exp (-(L+w)) + exp (-2*(L+w)) - exp (-(opening L : ℂ) / 3 * (L+w))) =
      exp (-w) * dslope exp 0 (small L w) * divisor L w + exp (-2*w) := by
  have h₁ : exp (2*L) * exp (-(L+w)) * exp (-(L:ℂ)) = exp (-w) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  have h₂ : exp (2*L) * exp (-2*(L+w)) = exp (-2*w) := by
    rw [← exp_add]
    congr 1
    ring
  rw [split_exponent hL, exp_add, exp_first (small L w), ← h₁, ← h₂]
  unfold small
  ring

lemma tilt_eq {L : ℝ} {w : ℂ} (hL : (L:ℂ) ≠ 0) (hd : divisor L w ≠ 0) :
    tilt L w = exp (-w) * dslope exp 0 (small L w) + exp (-2*w) / divisor L w := by
  have hp : (L:ℂ) * exp (2*L) / (L+w) = exp (2*L) / divisor L w := by
    rw [← divisor_mul hL, mul_div_mul_left _ _ hL]
  rw [tilt, hp, div_mul_eq_mul_div, numerator hL, add_div, mul_div_cancel_right₀ _ hd]

lemma first_order {L : ℝ} {w : ℂ} (hL : (L:ℂ) ≠ 0) (hd : divisor L w ≠ 0) :
    (L:ℂ) * (tilt L w - leading w) =
      exp (-w) * ((L:ℂ) * small L w * remainder (small L w)) + correction w / divisor L w := by
  have hc : (L:ℂ) * (exp (-2*w) / divisor L w - exp (-2*w)) = correction w / divisor L w := by
    apply (eq_div_iff hd).mpr
    rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hd]
    unfold correction
    linear_combination -exp (-2*w) * divisor_mul hL w
  rw [tilt_eq hL hd, leading, ← hc, mul_assoc (L:ℂ) (small L w), ← exp_second]
  ring

lemma tendsto_divisor (w : ℂ) :
    Tendsto (fun p : ℝ × ℂ => divisor p.1 p.2)
      ((atTop : Filter ℝ) ×ˢ 𝓝 w) (𝓝 1) := by
  have hl : Tendsto (@Prod.fst ℝ ℂ) (atTop ×ˢ 𝓝 w) atTop := tendsto_fst
  have hw : Tendsto (@Prod.snd ℝ ℂ) (atTop ×ˢ 𝓝 w) (𝓝 w) := tendsto_snd
  have hi : Tendsto (fun p : ℝ × ℂ => (p.1:ℂ)⁻¹) (atTop ×ˢ 𝓝 w) (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_zero] using
      (tendsto_inv_atTop_zero.comp hl).ofReal
  simpa only [divisor, div_eq_mul_inv, mul_zero, add_zero] using
    (hw.mul hi).const_add (1:ℂ)

lemma tendsto_small (w : ℂ) :
    Tendsto (fun p : ℝ × ℂ => small p.1 p.2)
      ((atTop : Filter ℝ) ×ˢ 𝓝 w) (𝓝 0) := by
  have hl : Tendsto (@Prod.fst ℝ ℂ) (atTop ×ˢ 𝓝 w) atTop := tendsto_fst
  have he : Tendsto (fun p : ℝ × ℂ => exp (-(p.1:ℂ))) (atTop ×ˢ 𝓝 w) (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_exp, ofReal_neg, ofReal_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hl).ofReal
  simpa only [small, zero_mul, neg_zero] using (he.mul (tendsto_divisor w)).neg

lemma tendsto_scaled (w : ℂ) :
    Tendsto (fun p : ℝ × ℂ => (p.1:ℂ) * small p.1 p.2)
      ((atTop : Filter ℝ) ×ˢ 𝓝 w) (𝓝 0) := by
  have hl : Tendsto (@Prod.fst ℝ ℂ) (atTop ×ˢ 𝓝 w) atTop := tendsto_fst
  have he : Tendsto (fun p : ℝ × ℂ => (p.1:ℂ) * exp (-(p.1:ℂ))) (atTop ×ˢ 𝓝 w) (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, ofReal_mul, ofReal_exp, ofReal_neg,
      ofReal_zero] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hl).ofReal
  simpa only [small, mul_neg, mul_assoc, zero_mul, neg_zero] using
    (he.mul (tendsto_divisor w)).neg

end Expansion

open Expansion

/-- Locally uniform first variation of the reciprocal activity. -/
theorem expansion (w : ℂ) :
    Tendsto (fun p : ℝ × ℂ => (p.1:ℂ) * (tilt p.1 p.2 - leading p.2))
      ((atTop : Filter ℝ) ×ˢ 𝓝 w) (𝓝 (correction w)) := by
  have hl : Tendsto (@Prod.fst ℝ ℂ) (atTop ×ˢ 𝓝 w) atTop := tendsto_fst
  have hw : Tendsto (@Prod.snd ℝ ℂ) (atTop ×ˢ 𝓝 w) (𝓝 w) := tendsto_snd
  have hc : Continuous correction := by unfold correction; fun_prop
  have hd := tendsto_divisor w
  have hr := remainder_continuous.tendsto.comp (tendsto_small w)
  have hs := hw.neg.cexp.mul ((tendsto_scaled w).mul hr)
  have hq := ((hc.tendsto w).comp hw).div hd one_ne_zero
  have h := hs.add hq
  rw [zero_mul, mul_zero, zero_add, div_one] at h
  apply h.congr'
  filter_upwards [hl.eventually (eventually_gt_atTop 0), hd.eventually_ne one_ne_zero]
    with p hp hpd
  exact (first_order (ofReal_ne_zero.mpr hp.ne') hpd).symm

end
end MayerRatios.Slit
