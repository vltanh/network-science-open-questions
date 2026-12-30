module

public import MayerRatios.SwitchOdds

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b p : ℝ} {s t : ℂ}

namespace Phase

def R (p : ℝ) (s : ℂ) := 1 + (q p s.re:ℂ)*Complex.exp (-(s.im:ℂ)*Complex.I)

lemma qpos (hp : 0 < p) (hp' : p ≤ 1) (x : ℝ) : 0 ≤ q p x :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr hp') hp.le) (Real.exp_pos _).le

lemma components (p : ℝ) (s : ℂ) :
    (R p s).re = 1+q p s.re*Real.cos s.im ∧ (R p s).im = -q p s.re*Real.sin s.im := by
  simp [R,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]

lemma R_ne (hp : 0 < p) (hp' : p ≤ 1) (hs : 0 ≤ s.im) (hy : s.im < Real.pi) :
    R p s ≠ 0 := by
  intro he
  obtain ⟨h₁,h₂⟩ := components p s
  rw [he,Complex.zero_re] at h₁
  rw [he,Complex.zero_im] at h₂
  rcases hs.eq_or_lt with h|h
  · rw [← h,Real.cos_zero] at h₁
    linarith [qpos hp hp' s.re]
  rcases (mul_eq_zero.mp h₂.symm) with hq|hi
  · rw [neg_eq_zero.mp hq] at h₁
    linarith
  exact (Real.sin_pos_of_pos_of_lt_pi h hy).ne' hi

lemma Bfactor (hp : 0 < p) (s : ℂ) : B 1 p s = p*Complex.exp (-s)*R p s := by
  have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h : q p s.re * Complex.exp (-(s.im:ℂ)*Complex.I) =
      (1-(p:ℂ))/p*Complex.exp (-s) := by
    rw [q,ratio]
    push_cast
    rw [mul_assoc,← Complex.exp_add,show -(s.re:ℂ) + -(s.im:ℂ)*Complex.I = -s by
      simp [neg_mul,← neg_add]]
  rw [B,R,h,Complex.ofReal_one,
    show -(1+(1:ℂ))*s = -s + -s by ring,Complex.exp_add]
  field_simp

lemma gfactor (hp : 0 < p) (s : ℂ) : g p s = s * Complex.exp s / R p s / p := by
  rw [g,Bfactor hp,Complex.exp_neg]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

lemma sin_mul (y : ℝ) : Real.sin y = y*Real.sinc y := by
  by_cases h : y = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h,mul_div_cancel₀ _ h]

lemma sine (s : ℂ) : (s * Complex.exp s).im = Real.exp s.re * s.im * T s := by
  rw [Complex.mul_im,Complex.exp_re,Complex.exp_im,sin_mul,T,c]
  ring

end Phase

namespace Phase

lemma timesR (p : ℝ) (s : ℂ) :
    (s*Complex.exp s).im*(R p s).re - (s*Complex.exp s).re*(R p s).im =
      Real.exp s.re*s.im * J p s := by
  rw [(components p s).1,(components p s).2,Complex.mul_im,Complex.mul_re,
    Complex.exp_im,Complex.exp_re,J,T,c]
  have h := Real.sin_sq_add_cos_sq s.im
  rw [sin_mul] at h ⊢
  linear_combination -Real.exp s.re*s.im*q p s.re * h

lemma gimag (hp : 0 < p) (s : ℂ) :
    (g p s).im = Real.exp s.re*s.im * J p s/(p*‖R p s‖^2) := by
  rw [gfactor hp,Complex.div_ofReal_im,Complex.div_im,← sub_div, timesR,Complex.sq_norm]
  ring

end Phase

open Phase

/-- Phase tests for the inverse activity. -/
theorem phaseJ (hp : 0 < p) (hp' : p ≤ 1) (hs : 0 ≤ s.im) (hy : s.im < Real.pi) :
    B 1 p s ≠ 0 ∧
    (s * Complex.exp s).im = Real.exp s.re * s.im * T s ∧
    (g p s).im = Real.exp s.re * s.im * J p s /
      (p * ‖1 + (q p s.re:ℂ)*Complex.exp (-(s.im:ℂ)*Complex.I)‖^2) := by
  refine ⟨?_,sine s,gimag hp s⟩
  rw [Bfactor hp]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') (Complex.exp_ne_zero _))
    (R_ne hp hp' hs hy)

end
end MayerRatios.Switch
