module

public import MayerRatios.ThresholdDefs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

namespace MayerRatios.Threshold.Curve

open Filter Topology MeasureTheory Complex Metric
open scoped Classical ComplexConjugate
noncomputable section

variable {a : ℝ} {τ : Measure ℝ}

def pt (x y : ℝ) := (x:ℂ) + (y:ℂ)*I

@[simp] theorem pt_re (x y : ℝ) : (pt x y).re = x := by simp [pt]

@[simp] theorem pt_im (x y : ℝ) : (pt x y).im = y := by simp [pt]

@[simp] theorem pt_zero (x : ℝ) : pt x 0 = x := by simp [pt]

@[simp] theorem pt_parts (s : ℂ) : pt s.re s.im = s := by simp [pt]

theorem finite_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ht : Thresholds a τ) {f : ℝ → E} (hf : Continuous f) : Integrable f τ := by
  let := ht.law
  have h : IntegrableOn f (Set.Icc a (2*a)) τ :=
    ContinuousOn.integrableOn_compact isCompact_Icc hf.continuousOn
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem ht.bounds] at h

theorem positive_integral (ht : Thresholds a τ) {f : ℝ → ℝ} (hf : Continuous f)
    (hp : ∀ᵐ t ∂τ, 0 < f t) : 0 < ∫ t, f t ∂τ := by
  let := ht.law
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) (finite_integral ht hf)]
  refine lt_of_lt_of_le (show 0 < τ Set.univ by simp) (measure_mono_ae ?_)
  filter_upwards [hp] with t h _
  exact h.ne'

theorem integrate_re (ht : Thresholds a τ) {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ t, f t ∂τ).re = ∫ t, (f t).re ∂τ := (integral_re (finite_integral ht hf)).symm

theorem integrate_im (ht : Thresholds a τ) {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ t, f t ∂τ).im = ∫ t, (f t).im ∂τ := (integral_im (finite_integral ht hf)).symm

theorem twist (τ : Measure ℝ) (s w : ℂ) :
    exp w * F τ s = ∫ t : ℝ, exp (w + (t:ℂ)*s) ∂τ := by
  simp only [F, exp_add, integral_const_mul]

def tilt (a : ℝ) (τ : Measure ℝ) (s : ℂ) := exp (-(a:ℂ)*s) * F τ s

def LogQ (a : ℝ) (τ : Measure ℝ) (s : ℂ) := (a:ℂ)*s + log (tilt a τ s) - log s

def angle (a : ℝ) (τ : Measure ℝ) (x y : ℝ) := (LogQ a τ (pt x y)).im

theorem tilt_im (ht : Thresholds a τ) {s : ℂ}
    (hy : s.im ∈ Set.Ico 0 (Real.pi / a)) : 0 ≤ (tilt a τ s).im := by
  have hi := (lt_div_iff₀' ht.pos).mp hy.2
  rw [tilt, twist, integrate_im ht (by fun_prop)]
  apply integral_nonneg_of_ae
  filter_upwards [ht.bounds] with t ht'
  simp only [exp_im, add_im, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, neg_zero, zero_mul,
    add_zero]
  apply mul_nonneg (Real.exp_pos _).le
  refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
  · nlinarith [mul_le_mul_of_nonneg_right ht'.1 hy.1]
  · nlinarith [mul_le_mul_of_nonneg_right ht'.2 hy.1]

theorem tilt_mid (ht : Thresholds a τ) {s : ℂ}
    (hy : s.im ∈ Set.Ico 0 (Real.pi / a)) : 0 < (tilt (3*a/2) τ s).re := by
  have hi := (lt_div_iff₀' ht.pos).mp hy.2
  rw [tilt, twist, integrate_re ht (by fun_prop)]
  apply positive_integral ht (by fun_prop)
  filter_upwards [ht.bounds] with t ht'
  simp only [exp_re, add_im, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, neg_zero, zero_mul,
    add_zero]
  apply mul_pos (Real.exp_pos _)
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right ht'.1 hy.1]
  · nlinarith [mul_le_mul_of_nonneg_right ht'.2 hy.1]

theorem tilt_slit (ht : Thresholds a τ) {s : ℂ}
    (hy : s.im ∈ Set.Ico 0 (Real.pi / a)) : tilt a τ s ∈ slitPlane := by
  have hi := (lt_div_iff₀' ht.pos).mp hy.2
  have hp := tilt_mid ht hy
  have he : tilt (3*a/2) τ s = exp (-(a:ℂ)*s/2) * tilt a τ s := by
    rw [tilt, tilt, ← mul_assoc, ← exp_add]
    push_cast
    ring_nf
  rw [he, mul_re] at hp
  refine or_iff_not_imp_right.mpr fun h => ?_
  rw [not_not] at h
  rw [h, mul_zero, sub_zero] at hp
  have hc : 0 < (exp (-(a:ℂ)*s/2)).re := by
    rw [exp_re]
    apply mul_pos (Real.exp_pos _)
    apply Real.cos_pos_of_mem_Ioo
    simp only [div_ofNat_im, mul_im, neg_re, neg_im, ofReal_re, ofReal_im, neg_zero, zero_mul,
      add_zero]
    constructor <;> nlinarith [mul_nonneg ht.pos.le hy.1, Real.pi_pos]
  exact pos_of_mul_pos_right hp hc.le

theorem F_ne (ht : Thresholds a τ) {s : ℂ} (hy : s.im ∈ Set.Ico 0 (Real.pi / a)) :
    F τ s ≠ 0 := right_ne_zero_of_mul (slitPlane_ne_zero (tilt_slit ht hy))

theorem exp_LogQ (ht : Thresholds a τ) {s : ℂ}
    (hy : s.im ∈ Set.Ico 0 (Real.pi / a)) (hs : s ≠ 0) :
    exp (LogQ a τ s) = F τ s / s := by
  rw [LogQ, exp_sub, exp_add, exp_log hs, exp_log (slitPlane_ne_zero (tilt_slit ht hy)),
    tilt, ← mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_mul]

end
end MayerRatios.Threshold.Curve
