module

public import MayerRatios.SwitchPhase
public import MayerRatios.BarrierThreshold

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b p : ℝ} {s t : ℂ}

namespace Axis

open Phase

lemma shiftedB (hp : 0 < p) (x : ℝ) (w : ℂ) :
    B 1 p (x+w) = p*Complex.exp (-(x:ℂ))*
      (Complex.exp (-w)+(q p x:ℂ)*Complex.exp (-(2*w))) := by
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [B,Complex.ofReal_one,neg_add,Complex.exp_add,q,ratio]
  push_cast
  rw [show -(1+(1:ℂ))*(x+w) = (-(x:ℂ) + -x) + -(2*w) by ring,
    Complex.exp_add,Complex.exp_add]
  field_simp

lemma shift (hp : 0 < p) {x : ℝ} (he : pair p x t) (w : ℂ) (hw : t = x+w) :
    (x+w)*(1+(q p x:ℂ)) = x*(Complex.exp (-w)+(q p x:ℂ)*Complex.exp (-(2*w))) := by
  have h : B 1 p x = p*Complex.exp (-(x:ℂ))*(1+(q p x:ℂ)) := by
    simpa using shiftedB hp x 0
  apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (Complex.exp_ne_zero (-(x:ℂ))))
  rw [pair,h,hw,shiftedB hp] at he
  linear_combination he

lemma sin_bound (w : ℂ) (hw : 0 < w.re) (hv : w.im ≠ 0) :
    |(Complex.exp (-w)).im| < |w.im| := by
  rw [Complex.exp_im,Complex.neg_re,Complex.neg_im,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.exp_pos _).le)
  rw [abs_neg]
  exact mul_lt_of_lt_one_left (abs_pos.mpr hv) (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hw))

lemma imaginary (w : ℂ) (hw : 0 < w.re) (hv : w.im ≠ 0)
    {x q : ℝ} (hx : x < 0) (hq : 0 ≤ q) (hh : -x*(1+2*q) ≤ 1+q)
    (he : (x+w)*(1+(q:ℂ)) = x*(Complex.exp (-w)+(q:ℂ)*Complex.exp (-(2*w)))) : False := by
  have h₀ := congrArg Complex.im he
  simp only [Complex.mul_im,Complex.one_re,Complex.one_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,add_zero,zero_mul,zero_add,mul_zero] at h₀
  have h₁ := sin_bound w hw hv
  have h₂ := sin_bound (2*w) (by simpa using hw) (by simpa using hv)
  rw [show (2*w).im = 2*w.im by simp,abs_mul,abs_of_pos (show (0:ℝ)<2 from zero_lt_two)] at h₂
  have h₃ := (abs_add_le (Complex.exp (-w)).im (q*(Complex.exp (-(2*w))).im)).trans_lt
    (add_lt_add_of_lt_of_le h₁ ((show |q*(Complex.exp (-(2*w))).im| ≤ q*(2*|w.im|) from by
      rw [abs_mul,abs_of_nonneg hq]; exact mul_le_mul_of_nonneg_left h₂.le hq)))
  have h₄ := congrArg abs h₀
  rw [abs_mul,abs_of_pos (by positivity : 0 < 1+q),abs_mul,abs_of_neg hx] at h₄
  linarith only [mul_lt_mul_of_pos_left h₃ (neg_pos.mpr hx),mul_le_mul_of_nonneg_right hh (abs_nonneg w.im),h₄]

end Axis

lemma Axis.real (w : ℂ) (hw : 0 < w.re) (hv : w.im = 0)
    {x q : ℝ} (hx : x < 0) (hq : 0 ≤ q) (hh : -x*(1+2*q) ≤ 1+q)
    (he : (x+w)*(1+(q:ℂ)) = x*(Complex.exp (-w)+(q:ℂ)*Complex.exp (-(2*w)))) : False := by
  have hr : w = (w.re:ℂ) := Complex.ext rfl hv
  rw [hr,← Complex.ofReal_neg,← Complex.ofReal_exp,← Complex.ofReal_ofNat (n := 2),
    ← Complex.ofReal_mul,← Complex.ofReal_neg,← Complex.ofReal_exp] at he
  have he' : (x+w.re)*(1+q) = x*(Real.exp (-w.re)+q*Real.exp (-(2*w.re))) := by
    exact_mod_cast he
  have h₁ := Real.add_one_lt_exp (neg_ne_zero.mpr hw.ne')
  have h₂ := Real.add_one_lt_exp (neg_ne_zero.mpr (mul_pos zero_lt_two hw).ne')
  have h₃ := add_lt_add_of_lt_of_le h₁ (mul_le_mul_of_nonneg_left h₂.le hq)
  linarith only [he',mul_lt_mul_of_neg_left h₃ hx,mul_le_mul_of_nonneg_right hh hw.le]

lemma Axis.positive (hp : 0 < p) (hp' : p ≤ 1) {x : ℝ} (hx : 0 ≤ x)
    (he : pair p x t) : t.re ≤ x := by
  let κ := square one_pos le_rfl hp hp'
  by_contra! ht
  have h := congrArg norm he
  change ‖t*κ.β x‖ = ‖(x:ℂ)*κ.β t‖ at h
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg hx,κ.real_value,
    Complex.norm_of_nonneg (κ.major_pos _).le] at h
  have hn := (κ.norm t).trans (κ.major_anti ht.le)
  have hr : x < ‖t‖ := ht.trans_le t.re_le_norm
  exact (mul_lt_mul_of_pos_right hr (κ.major_pos _)).not_ge
    (h.trans_le (mul_le_mul_of_nonneg_left hn hx))

/-- No competitor can lie strictly to the right on the real part of the boundary. -/
theorem realSide (hp : 0 < p) (hp' : p ≤ 1) (hs : s ∈ region p) (hy : s.im = 0) :
    noRight p s := by
  intro t ht
  obtain ⟨x,rfl⟩ := (show ∃ x : ℝ, s = x from ⟨s.re,Complex.ext rfl hy⟩)
  change t.re ≤ x
  rcases le_or_gt 0 x with h|h
  · exact Axis.positive hp hp' h ht
  have hu := hs.2.2.2
  simp only [J,T,c,Complex.ofReal_re,Complex.ofReal_im,Real.sinc_zero,Real.cos_zero] at hu
  have hh : -x*(1+2*q p x) ≤ 1+q p x := by linarith
  by_contra! h'
  let w := t-(x:ℂ)
  have hw : 0 < w.re := by simpa [w] using h'
  have he := Axis.shift hp ht w (by simp [w])
  rcases eq_or_ne w.im 0 with hv|hv
  · exact Axis.real w hw hv h (Phase.qpos hp hp' x) hh he
  exact Axis.imaginary w hw hv h (Phase.qpos hp hp' x) hh he

end
end MayerRatios.Switch
