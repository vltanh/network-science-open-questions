module

public import MayerRatios.ThresholdArcBase

@[expose] public section

namespace MayerRatios.Threshold.Curve

open Filter Topology MeasureTheory Complex Metric
open scoped Classical ComplexConjugate
noncomputable section

variable {a : ℝ} {τ : Measure ℝ}

/-- The logarithm of the transform with argument measured from the left support point. -/
def logF (a : ℝ) (τ : Measure ℝ) (s : ℂ) := (a:ℂ)*s + log (tilt a τ s)

def G (τ : Measure ℝ) (s : ℂ) := dF τ s / F τ s - 1 / s

theorem exp_logF (ht : Thresholds a τ) {s : ℂ} (hy : s.im ∈ Set.Ico 0 (Real.pi / a)) :
    exp (logF a τ s) = F τ s := by
  rw [logF, exp_add, exp_log (slitPlane_ne_zero (tilt_slit ht hy)),
    tilt, ← mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_mul]

theorem logF_bounds (ht : Thresholds a τ) {s : ℂ} (hy : s.im ∈ Set.Ico 0 (Real.pi / a)) :
    a*s.im ≤ (logF a τ s).im ∧ (logF a τ s).im < a*s.im + Real.pi := by
  simp only [logF, add_im, mul_im, ofReal_im, ofReal_re, zero_mul, add_zero, log_im]
  have hs : 0 < (tilt a τ s).re ∨ (tilt a τ s).im ≠ 0 := tilt_slit ht hy
  exact ⟨le_add_of_nonneg_right (arg_nonneg_iff.mpr (tilt_im ht hy)),
    add_lt_add_right (arg_lt_pi_iff.mpr (hs.imp_left le_of_lt)) _⟩

theorem log_deriv (ht : Thresholds a τ) (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s)
    {s : ℂ} (h : s ∈ slitPlane) (hy : s.im ∈ Set.Ico 0 (Real.pi / a)) :
    HasDerivAt (LogQ a τ) (G τ s) s := by
  have hu := (((hasDerivAt_id' s).const_mul (-(a:ℂ))).cexp.mul (hd s)).clog (tilt_slit ht hy)
  have hd' := (((hasDerivAt_id' s).const_mul (a:ℂ)).add hu).sub
    ((hasDerivAt_id' s).clog h)
  convert hd' using 1
  · rfl
  dsimp only [G, Pi.mul_apply]
  have hf := F_ne ht hy
  have he := exp_ne_zero (-(a:ℂ)*s)
  field_simp
  ring

theorem centered (ht : Thresholds a τ) {s : ℂ} (hy : s.im ∈ Set.Ico 0 (Real.pi / a))
    (c : ℝ) :
    dF τ s / F τ s - c =
      ∫ t : ℝ, ((t:ℂ)-c) * exp ((t:ℂ)*s - logF a τ s) ∂τ := by
  simp only [exp_sub, exp_logF ht hy, ← mul_div_assoc, sub_mul, integral_div]
  rw [integral_sub (finite_integral ht (by fun_prop)) (finite_integral ht (by fun_prop)),
    integral_const_mul, sub_div, ← F, ← dF, mul_div_cancel_right₀ _ (F_ne ht hy)]

/-- Center each threshold at the point whose exponential has the transform's argument. -/
theorem logF_im_deriv (ht : Thresholds a τ) {s : ℂ} (hy : s.im ∈ Set.Ioo 0 (Real.pi / a)) :
    0 ≤ (dF τ s / F τ s).im := by
  have hy' := Set.Ioo_subset_Ico_self hy
  let c := (logF a τ s).im / s.im
  have he : c*s.im = (logF a τ s).im := div_mul_cancel₀ _ hy.1.ne'
  have hu := logF_bounds ht hy'
  have hi := (lt_div_iff₀' ht.pos).mp hy.2
  rw [← sub_zero (dF τ s / F τ s).im, ← ofReal_im c, ← sub_im, centered ht hy',
    integrate_im ht (by fun_prop)]
  apply integral_nonneg_of_ae
  filter_upwards [ht.bounds] with t ht'
  simp only [mul_im, sub_re, sub_im, ofReal_im, ofReal_re, sub_zero, zero_mul, add_zero, exp_im]
  have hlo := mul_le_mul_of_nonneg_right ht'.1 hy.1.le
  have hh := mul_le_mul_of_nonneg_right ht'.2 hy.1.le
  rcases le_total c t with hc | hc
  · apply mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg (Real.exp_pos _).le _)
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · nlinarith [mul_le_mul_of_nonneg_right hc hy.1.le]
    · nlinarith
  · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc)
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le
    · nlinarith [mul_le_mul_of_nonneg_right hc hy.1.le]
    · nlinarith

theorem on_slit {s : ℂ} (hy : 0 < s.im) : s ∈ slitPlane := Or.inr hy.ne'

theorem G_pos (ht : Thresholds a τ) {s : ℂ} (hy : s.im ∈ Set.Ioo 0 (Real.pi / a)) :
    0 < (G τ s).im := by
  rw [G, sub_im, one_div, inv_im]
  have hn := normSq_pos.mpr (slitPlane_ne_zero (on_slit hy.1))
  exact sub_pos.mpr ((div_neg_of_neg_of_pos (neg_neg_of_pos hy.1) hn).trans_le
    (logF_im_deriv ht hy))

theorem imag_deriv {f : ℂ → ℂ} {x : ℝ} {d : ℂ} (h : HasDerivAt f d (x:ℂ)) :
    HasDerivAt (fun t : ℝ => (f t).im) d.im x := by
  simpa using (h.mul_const (-I)).real_of_complex

theorem angle_deriv (ht : Thresholds a τ) (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / a)) (x : ℝ) :
    HasDerivAt (fun t => angle a τ t y) (G τ (pt x y)).im x := by
  have hs : (pt x y).im ∈ Set.Ioo 0 (Real.pi / a) := by simpa
  have h := log_deriv ht hd (on_slit hs.1) (Set.Ioo_subset_Ico_self hs)
  apply imag_deriv (f := LogQ a τ ∘ fun z : ℂ => z + y*I)
  simpa using h.comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).add_const ((y:ℂ)*I))

theorem angle_mono (ht : Thresholds a τ) (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / a)) :
    StrictMono (fun x => angle a τ x y) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(angle_deriv ht hd hy x).deriv]
  exact G_pos ht (by simpa)

end
end MayerRatios.Threshold.Curve
