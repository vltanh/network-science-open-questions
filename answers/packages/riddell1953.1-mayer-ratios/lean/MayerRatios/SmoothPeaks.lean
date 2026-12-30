module

public import MayerRatios.SmoothTilt

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Peaks

variable {u v : Jets} {l r c h X C : ℝ} {s w : ℂ}

namespace Tilt

def weighted (u v : Jets) (h X : ℝ) (w : ℂ) :=
  average u (X+w) +
    (tiny h X:ℂ) * average (rescale v (1+h) (X^2)) (X+w) +
    (tiny (3*h) X:ℂ) * average (rescale v 1 (X^2)) (X+w)

def normalized (u v : Jets) (h X : ℝ) (w : ℂ) :=
  weighted u v h X w / (scale h X:ℂ)

lemma first_scale (h X : ℝ) :
    tiny h X * Real.exp (-(1+h)*X) = scale h X := by
  rw [tiny,scale,← Real.exp_add]
  congr 1
  ring

lemma second_scale (h X : ℝ) :
    tiny (3*h) X * Real.exp (-1*X) = scale h X := by
  rw [tiny,scale,← Real.exp_add]
  congr 1
  ring

lemma both (h X : ℝ) (w : ℂ) :
    (tiny h X:ℂ) * Complex.exp (((1+h:ℝ):ℂ)* -(X+w)) +
      (tiny (3*h) X:ℂ) * Complex.exp (((1:ℝ):ℂ)* -(X+w)) =
      (scale h X:ℂ) * Barrier.Over.D h w := by
  simp only [Barrier.Over.D,tiny,scale]
  push_cast
  rw [mul_add,add_comm (Complex.exp _ * _)]
  congr 1 <;> rw [← Complex.exp_add,← Complex.exp_add] <;> congr 1 <;> ring

lemma peaks_error (hu : Density u) (hd : Located u (1+2*h) 2)
    (ha : Density (rescale v (1+h) (X^2))) (hb : Density (rescale v 1 (X^2)))
    (ha' : Located (rescale v (1+h) (X^2)) (1+h) (1+h+1/X^2))
    (hb' : Located (rescale v 1 (X^2)) 1 (1+1/X^2))
    (hh : 0 < h) (hC : 0 < C) (hx : 1+C ≤ X) (hw : 0 ≤ w.re) (hw' : ‖w‖ ≤ C*X) :
    ‖normalized u v h X w - Barrier.Over.D h w‖ ≤ tiny h X + 4*((1+C)/X) := by
  have hn := scale_pos h X
  rw [normalized,div_sub' (Complex.ofReal_ne_zero.mpr hn.ne'),norm_div,
    Complex.norm_of_nonneg hn.le,div_le_iff₀ hn,← both]
  have h₀ := back hu hd hh (show 0 ≤ X by linarith) hw
  have h₁ := mul_le_mul_of_nonneg_left (bump ha ha' (by positivity) hC hx hw hw')
    (tiny_pos h X).le
  have h₂ := mul_le_mul_of_nonneg_left (bump hb hb' zero_le_one hC hx hw hw')
    (tiny_pos (3*h) X).le
  rw [← mul_assoc,first_scale] at h₁
  rw [← mul_assoc,second_scale] at h₂
  unfold weighted
  rw [add_sub_add_comm,add_sub_assoc,← mul_sub,← mul_sub]
  have hm {a b : ℝ} {q : ℂ} (ha : 0 ≤ a) (hm : a * ‖q‖ ≤ b) : ‖(a:ℂ)*q‖ ≤ b := by
    rw [norm_mul,Complex.norm_of_nonneg ha]
    exact hm
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₀ (hm (tiny_pos _ _).le h₁))) (hm (tiny_pos _ _).le h₂)).trans ?_)
  exact le_of_eq (by ring)

lemma divide {x a D : ℂ} {d : ℝ} (hd : d < 1)
    (hx : ‖x-D‖ ≤ d) (ha : ‖a-2‖ ≤ d) (hD : ‖D/2‖ ≤ 1) :
    ‖x/a - D/2‖ ≤ 2*d := by
  have h₀ := norm_sub_norm_le (2:ℂ) a
  rw [Complex.norm_ofNat,norm_sub_rev] at h₀
  have h₁ : 1 < ‖a‖ := by linarith only [h₀,ha,hd]
  have hp := zero_lt_one.trans h₁
  rw [div_sub' (norm_pos_iff.mp hp),norm_div,div_le_iff₀ hp,
    show x - a * (D/2) = x-D - (a-2)*(D/2) by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have h₂ := (mul_le_of_le_one_right (norm_nonneg _) hD).trans ha
  linarith only [hx,h₂,mul_le_mul_of_nonneg_left h₁.le ((norm_nonneg _).trans ha)]

lemma normalized_tilt (hu : Density u) (ha : Density (rescale v (1+h) (X^2)))
    (hb : Density (rescale v 1 (X^2)))
    (he : ∀ s : ℂ, kernel (measure (addPair u v h X)) s = average (addPair u v h X) s)
    (w : ℂ) :
    tilt (measure (addPair u v h X)) X w =
      normalized u v h X w / normalized u v h X 0 := by
  rw [tilt,he,he,combine _ _ hu ha hb,combine _ _ hu ha hb,
    mul_div_mul_left _ _ (inv_ne_zero (Complex.ofReal_ne_zero.mpr (total_pos _ _).ne')),
    normalized,normalized,div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr
      (scale_pos _ _).ne'),weighted,weighted,add_zero]

lemma converge_error (hh : 0 < h) (C : ℝ) :
    Tendsto (fun X => tiny h X + 4*((1+C)/X)) atTop (𝓝 0) := by
  simpa only [mul_zero,add_zero,id_eq] using (tiny_limit hh).add
    ((tendsto_const_nhds (x := (1+C))).div_atTop tendsto_id |>.const_mul 4)

end Tilt

end
end MayerRatios.Sector.Smooth
