module

public import MayerRatios.SwitchInitialSinc

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Reference

variable {y v u : ℝ}

lemma sinc_positive (hy : 0 < y) (hp : y < Real.pi) : 0 < Real.sinc y :=
  Real.sinc_pos (by rwa [abs_of_pos hy])

lemma root_parts {w : ℂ} (he : W y 0 w = 0) :
    Real.sinc y * w.re + c y = -(Real.exp (-w.re) * Real.cos |w.im|) ∧
    Real.sinc y * |w.im| = Real.exp (-w.re) * Real.sin |w.im| := by
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp [W, Complex.exp_re] at hr
  simp [W, Complex.exp_im] at hi
  rcases le_total 0 w.im with h|h
  · rw [abs_of_nonneg h]
    constructor <;> linarith
  · rw [abs_of_nonpos h, Real.cos_neg, Real.sin_neg]
    constructor <;> linarith

lemma below_pi (hy : 0 < y) (hy' : y ≤ Real.pi/2) (hu : 0 < u)
    (hi : Real.sinc y * v = Real.exp (-u) * Real.sin v) : v < Real.pi := by
  have ha : 2 / Real.pi ≤ Real.sinc y := by
    rw [Real.sinc_of_ne_zero hy.ne', le_div_iff₀ hy]
    exact Real.mul_le_sin hy.le hy'
  have he : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  have h : Real.sinc y * v < 1 := by
    rw [hi]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (Real.exp_pos _).le (Real.sin_le_one _)) he
  by_contra! hv
  have hg := mul_le_mul ha hv Real.pi_pos.le ((by positivity : 0 ≤ 2 / Real.pi).trans ha)
  rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at hg
  linarith

lemma low_frequency (hy : 0 < y) (hy' : y ≤ Real.pi/2) (hu : 0 < u)
    (hi : Real.sinc y * v = Real.exp (-u) * Real.sin v) : v ≤ y := by
  have hp := below_pi hy hy' hu hi
  by_contra! hv
  have hv' := hy.trans hv
  have hs := sinc_falls ⟨hy.le, hy'.trans (half_le_self Real.pi_pos.le)⟩ ⟨hv'.le, hp.le⟩ hv
  have he : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  have hf := mul_lt_mul_of_pos_right hs hv'
  rw [sinc_mul hv', hi] at hf
  exact hf.not_ge (mul_le_of_le_one_left (Real.sin_pos_of_pos_of_lt_pi hv' hp).le he.le)

lemma high_frequency (hy : 0 < y) (hp : y < Real.pi) (hy' : Real.pi/2 ≤ y) (hu : 0 < u)
    (hr : Real.sinc y * u + c y = -(Real.exp (-u) * Real.cos v))
    (hi : Real.sinc y * v = Real.exp (-u) * Real.sin v) : v ≤ y := by
  have ha := sinc_positive hy hp
  have hc : 0 ≤ c y := neg_nonneg.mpr (Real.cos_nonpos_of_pi_div_two_le_of_le hy'
    (by linarith [Real.pi_pos]))
  have hm : (Real.sinc y * u + c y)^2 + (Real.sinc y * v)^2 = Real.exp (-u)^2 := by
    rw [hr, hi, neg_sq, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have hl : c y ^ 2 + (Real.sinc y * y)^2 = 1 := by
    rw [sinc_mul hy, c, neg_sq, Real.cos_sq_add_sin_sq]
  have he : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu)
  have he' : Real.exp (-u)^2 < 1 := by
    simpa using pow_lt_pow_left₀ he (Real.exp_pos _).le (show (2:ℕ) ≠ 0 by decide)
  by_contra! hv
  have h₁ := pow_le_pow_left₀ hc (le_add_of_nonneg_left (mul_pos ha hu).le) 2
  have h₂ := pow_le_pow_left₀ (mul_pos ha hy).le (mul_le_mul_of_nonneg_left hv.le ha.le) 2
  linarith only [hm, hl, he', h₁, h₂]

lemma frequency (hy : 0 < y) (hp : y < Real.pi) (hu : 0 < u)
    (hr : Real.sinc y * u + c y = -(Real.exp (-u) * Real.cos v))
    (hi : Real.sinc y * v = Real.exp (-u) * Real.sin v) : v ≤ y := by
  rcases le_total y (Real.pi/2) with h|h
  · exact low_frequency hy h hu hi
  · exact high_frequency hy hp h hu hr hi

end Reference

end
end MayerRatios.Switch
