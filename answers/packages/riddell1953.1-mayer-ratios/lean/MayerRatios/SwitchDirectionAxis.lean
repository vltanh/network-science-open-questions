module

public import MayerRatios.SwitchDefs

@[expose] public section

namespace MayerRatios.Switch.Direction

open Filter Topology
open scoped Classical
noncomputable section

variable {y b : ℝ} {w : ℂ}

lemma axis_re (hw : w.re = 0) :
    (W y b w).re = (c y + Real.cos w.im)*(1+2*b*Real.cos w.im) := by
  norm_num [W,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,hw,
    neg_mul,Real.cos_two_mul]
  ring

lemma axis_im (hw : w.re = 0) :
    (W y b w).im = Real.sinc y*w.im - (1+2*b*(c y+Real.cos w.im))*Real.sin w.im := by
  norm_num [W,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,hw,
    neg_mul,Real.sin_two_mul]
  ring

/-- Both imaginary roots of a conjugate pair satisfy the equations at positive frequency. -/
lemma axis (hw : w.re = 0) :
    W y b w = 0 ↔
      (c y+Real.cos |w.im|)*(1+2*b*Real.cos |w.im|) = 0 ∧
      Real.sinc y*|w.im| = (1+2*b*(c y+Real.cos |w.im|))*Real.sin |w.im| := by
  rw [Complex.ext_iff,axis_re hw,axis_im hw,Complex.zero_re,Complex.zero_im,
    sub_eq_zero,Real.cos_abs]
  rcases le_total 0 w.im with h | h
  · rw [abs_of_nonneg h]
  simp only [abs_of_nonpos h,Real.sin_neg,mul_neg,neg_inj]

lemma derivative (y b : ℝ) (w : ℂ) :
    deriv (W y b) w = (Real.sinc y:ℂ) - (1+2*b*(c y:ℂ))*Complex.exp (-w) -
      2*b*Complex.exp (-2*w) := by
  have h₀ := (((hasDerivAt_id' w).const_mul (Real.sinc y:ℂ)).add_const (c y:ℂ)).add_const (b:ℂ)
  have h₁ := (hasDerivAt_id' w).neg.cexp.const_mul (1+2*b*(c y:ℂ))
  have h₂ := ((hasDerivAt_id' w).const_mul (-2:ℂ)).cexp.const_mul (b:ℂ)
  have h := (h₀.add h₁).add h₂
  change HasDerivAt (W y b) _ w at h
  rw [h.deriv]
  dsimp only [Pi.neg_apply]
  ring

lemma slope_re (hw : w.re = 0) :
    (deriv (W y b) w).re = Real.sinc y+c y+2*b*Real.sin w.im^2 - (W y b w).re := by
  rw [derivative,axis_re hw,Real.sin_sq]
  norm_num [Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,hw,
    neg_mul,Real.cos_two_mul]
  ring

lemma slope_im (hw : w.re = 0) (he : 1+2*b*Real.cos w.im = 0) :
    (deriv (W y b) w).im = 2*b*(c y+Real.cos w.im)*Real.sin w.im := by
  rw [derivative]
  norm_num [Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,hw,
    neg_mul,Real.sin_two_mul]
  linear_combination Real.sin w.im * he

lemma neg_tangent_re (hw : w.re = 0) :
    (-tangent y w).re = 2*(-Real.cos w.im)*(c y+Real.cos w.im) := by
  norm_num [tangent,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,hw,
    neg_mul,Real.cos_two_mul]
  ring

lemma neg_tangent_im (hw : w.re = 0) :
    (-tangent y w).im = 2*(c y+Real.cos w.im)*Real.sin w.im := by
  norm_num [tangent,Complex.exp_re,Complex.exp_im,Complex.mul_re,Complex.mul_im,hw,
    neg_mul,Real.sin_two_mul]
  ring

end
end MayerRatios.Switch.Direction
