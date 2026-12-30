module

public import MayerRatios.SwitchOdds

@[expose] public section

namespace MayerRatios.Switch.Boundary

open Barrier
open scoped Classical
noncomputable section

variable {y b p a : ℝ}

lemma ratio_iff (hb : admissible y b) :
    ratio p = odds y b ↔ q p (abscissa y b)*(1+2*b*c y) = b := by
  rw [odds,eq_div_iff hb.2.ne',q,Real.exp_neg,← div_eq_mul_inv,div_mul_eq_mul_div,
    div_eq_iff (Real.exp_pos _).ne']

lemma position (ha : 0 < Real.sinc y) : Real.sinc y * abscissa y b = c y + b :=
  mul_div_cancel₀ _ ha.ne'

lemma factor (hp : 0 < p) (x : ℝ) (w : ℂ) :
    B 1 p ((x:ℂ)+w) = ((p*Real.exp (-x):ℝ):ℂ) *
      (Complex.exp (-w) + (q p x:ℂ)*Complex.exp (-2*w)) := by
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [B,show -((x:ℂ)+w) = -(x:ℂ) + -w by ring,
    show -(1+(↑(1:ℝ):ℂ))*((x:ℂ)+w) = -(x:ℂ) + (-(x:ℂ) + -2*w) by push_cast; ring]
  simp only [Complex.exp_add,q,ratio,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_exp,Complex.ofReal_neg]
  field_simp

lemma scale (ha : 0 < a) (hp : 0 < p) (x D : ℝ) :
    a * (D * Real.exp x / (a*p)) * (p*Real.exp (-x)) = D := by
  rw [Real.exp_neg]
  have hx := Real.exp_pos x
  field_simp

/-- Translating the argument separates the two exponential terms of the gap transform. -/
lemma shift (hp : 0 < p) (ha : 0 < Real.sinc y) (hb : admissible y b)
    (he : ratio p = odds y b) (w : ℂ) :
    let x := abscissa y b
    let z := -((1+2*b*c y)*Real.exp x/(Real.sinc y*p) : ℝ)
    (Real.sinc y:ℂ) * H 1 p z (x+w) = W y b w := by
  intro x z
  let D := 1+2*b*c y
  have hz : (Real.sinc y:ℂ) * (z:ℂ) * ((p*Real.exp (-x):ℝ):ℂ) = -(D:ℂ) := by
    have h : Real.sinc y*z*(p*Real.exp (-x)) = -D := by
      dsimp only [z]
      rw [mul_neg,neg_mul,scale ha hp]
    exact_mod_cast h
  have hx : (Real.sinc y:ℂ) * (x:ℂ) = (c y:ℂ) + b := by
    exact_mod_cast position (b := b) ha
  have hq : (q p x:ℂ) * (D:ℂ) = b := by
    exact_mod_cast (ratio_iff hb).mp he
  rw [H,factor hp]
  calc
    _ = (Real.sinc y:ℂ)*w + (Real.sinc y:ℂ)*x -
        ((Real.sinc y:ℂ)*z*((p*Real.exp (-x):ℝ):ℂ))*
          (Complex.exp (-w)+(q p x:ℂ)*Complex.exp (-2*w)) := by ring
    _ = (Real.sinc y:ℂ)*w + ((c y:ℂ)+b) + (D:ℂ)*Complex.exp (-w) +
        ((q p x:ℂ)*(D:ℂ))*Complex.exp (-2*w) := by rw [hx,hz]; ring
    _ = _ := by rw [hq]; unfold D W; push_cast; ring

end
end MayerRatios.Switch.Boundary
