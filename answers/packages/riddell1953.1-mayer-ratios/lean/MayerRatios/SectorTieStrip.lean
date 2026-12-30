module

public import MayerRatios.SectorDefs
public import MayerRatios.ThresholdArcBase
public import MayerRatios.ThresholdLawAnalytic
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace MayerRatios.Sector.Tie

open Filter Topology MeasureTheory Threshold Threshold.Curve
open scoped Classical
noncomputable section

variable {τ : Measure ℝ} {s t u z : ℂ}

private lemma rotate (hz : |z.im| ≤ z.re) (hu : |u.im| ≤ 1/2) :
    0 ≤ (z * Complex.exp u).re := by
  have h₁ : 1/2 ≤ Real.cos u.im := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at h
    linarith only [h,Real.one_sub_sq_div_two_le_cos (x := u.im)]
  have h₂ : z.im * Real.sin u.im ≤ z.re * (1/2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hz (Real.abs_sin_le_abs.trans hu) (abs_nonneg _) ((abs_nonneg _).trans hz)
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h₁ ((abs_nonneg _).trans hz))
  rw [Complex.mul_re,Complex.exp_re,Complex.exp_im]
  linarith only [mul_le_mul_of_nonneg_left h₃ (Real.exp_pos u.re).le]

private lemma term (hz : |z.im| ≤ z.re) (hs : |s.im| ≤ 1/4)
    {a : ℝ} (ha : a ∈ Set.Icc (1:ℝ) (2*1)) :
    0 ≤ (z * ((a:ℂ)*Complex.exp ((a:ℂ)*(-s)))).re := by
  have hp := zero_le_one.trans ha.1
  have hi : |((a:ℂ)*(-s)).im| ≤ 1/2 := by
    rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      Complex.neg_im,abs_mul,abs_of_nonneg hp,abs_neg]
    exact (mul_le_mul ha.2 hs (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg hp (rotate hz hi)

lemma derivative (ht : Thresholds 1 τ) (z s : ℂ) :
    HasDerivAt (fun u => u - z * kernel τ u) (1 + z * dF τ (-s)) s := by
  have hk : HasDerivAt (kernel τ) (-dF τ (-s)) s := by
    have h := (derivative_threshold ht (-s)).comp s (hasDerivAt_neg s)
    rw [mul_neg_one] at h
    exact h
  simpa only [mul_neg,sub_neg_eq_add] using (hasDerivAt_id' s).fun_sub (hk.const_mul z)

lemma slope (ht : Thresholds 1 τ) (hz : |z.im| ≤ z.re) (hs : |s.im| ≤ 1/4) :
    0 < (1 + z * dF τ (-s)).re := by
  rw [Complex.add_re,Complex.one_re,dF,← integral_const_mul,integrate_re ht (by fun_prop)]
  exact add_pos_of_pos_of_nonneg one_pos
    (integral_nonneg_of_ae (ht.bounds.mono fun _ h => term hz hs h))

private lemma segment (hs : |s.im| ≤ 1/4) (ht : |t.im| ≤ 1/4)
    {r : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    |(s + (r:ℂ)*(t-s)).im| ≤ 1/4 := by
  rw [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,Complex.sub_im,show s.im + r*(t.im-s.im) = (1-r)*s.im + r*t.im by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr.2.le),abs_of_nonneg hr.1.le]
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr.2.le),
    mul_le_mul_of_nonneg_left ht hr.1.le]

/-- A positive real derivative along the segment precludes equal endpoint values. -/
lemma unique (ht : Thresholds 1 τ) (hz : |z.im| ≤ z.re)
    (hs : |s.im| ≤ 1/4) (hu : |t.im| ≤ 1/4)
    (h₁ : s = z * kernel τ s) (h₂ : t = z * kernel τ t) : t = s := by
  by_contra hne
  have hd := sub_ne_zero.mpr hne
  let γ := fun w : ℂ => s + w*(t-s)
  let H := fun w => w - z * kernel τ w
  let G := fun r : ℝ => (H (γ r) / (t-s)).re
  let g := fun r : ℝ => (1 + z * dF τ (-(γ r))).re
  have hg (r : ℝ) : HasDerivAt G (g r) r := by
    have hγ : HasDerivAt γ (t-s) (r:ℂ) := by
      simpa only [one_mul] using ((hasDerivAt_id' (r:ℂ)).mul_const (t-s)).const_add s
    have hh := ((derivative ht z (γ r)).comp (r:ℂ) hγ).div_const (t-s)
    rw [mul_div_cancel_right₀ _ hd] at hh
    exact hh.real_of_complex
  have he : G 0 = G 1 := by
    simp only [G,H,γ,Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_one,
      one_mul,add_sub_cancel,sub_eq_zero.mpr h₁,sub_eq_zero.mpr h₂]
  obtain ⟨r,hr,hg'⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun r _ => (hg r).continuousAt.continuousWithinAt) he (fun r _ => hg r)
  exact (slope ht hz (segment hs hu hr)).ne' hg'

end
end MayerRatios.Sector.Tie
