module

public import MayerRatios.SwitchInitial
public import MayerRatios.SwitchDirectionFrequency

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Direction

variable {y b : ℝ} {w : ℂ}

private lemma positive_slope (ha : 0 < Real.sinc y+c y) (hb : 0 ≤ b) (hw : w.re = 0)
    (he : W y b w = 0) : 0 < (deriv (W y b) w).re := by
  rw [slope_re hw,he,Complex.zero_re,sub_zero]
  exact add_pos_of_pos_of_nonneg ha (by positivity)

private lemma slope_ne (h : 0 < (deriv (W y b) w).re) : deriv (W y b) w ≠ 0 :=
  fun he => h.ne' (congrArg Complex.re he)

/-- The pair of stationary imaginary roots is simple for all admissible parameters. -/
theorem stationary (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (hw : w.re = 0) (hv : |w.im| = y) :
    (∀ r, W y r w = 0) ∧ deriv (W y b) w ≠ 0 := by
  have he (r : ℝ) : W y r w = 0 := by
    rw [axis hw,hv,sine hy]
    simp [c]
  exact ⟨he,slope_ne (positive_slope (sincSlope hy hp).1 hb.1 hw (he b))⟩

/-- All other imaginary roots are simple and their velocity has positive real part. -/
theorem moving (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (hw : w.re = 0) (hv : |w.im| ≠ y) (he : W y b w = 0) :
    enters y b ∧ deriv (W y b) w ≠ 0 ∧ 0 < (-tangent y w / deriv (W y b) w).re := by
  obtain ⟨hr,hi⟩ := (axis hw).mp he
  obtain ⟨hc,hb',hv',hd,hs,ht,hn⟩ := frequency hy hp hb (abs_nonneg _) hv hr hi
  have ha : 0 < Real.sinc y := Real.sinc_pos (by rwa [abs_of_pos hy])
  have hp' := positive_slope (add_pos ha hc) hb.1 hw he
  have hne := slope_ne hp'
  refine ⟨⟨hc,hb',|w.im|,hv',hd,hs⟩,hne,?_⟩
  rw [Real.cos_abs] at hd hn ht
  have hp₁ : 0 < (-tangent y w).re := by
    rw [neg_tangent_re hw]
    exact mul_pos (mul_pos zero_lt_two (neg_pos.mpr hn)) ht
  have hp₂ : 0 ≤ (-tangent y w).im * (deriv (W y b) w).im := by
    rw [neg_tangent_im hw,slope_im hw hd]
    convert mul_nonneg hb.1 (sq_nonneg (2*(c y+Real.cos w.im)*Real.sin w.im)) using 1
    ring
  have hn' := Complex.normSq_pos.mpr hne
  rw [Complex.div_re]
  exact add_pos_of_pos_of_nonneg (div_pos (mul_pos hp₁ hp') hn') (div_nonneg hp₂ hn'.le)

/-- Each crossing in the real frequency test gives an imaginary root. -/
theorem arrival (hy : 0 < y) (hp : y < Real.pi) (he : enters y b) :
    ∃ w : ℂ, w.re = 0 ∧ |w.im| ≠ y ∧ W y b w = 0 := by
  obtain ⟨_,_,v,hv,hd,hs⟩ := he
  have h : y < v := hp.trans hv
  let w : ℂ := ⟨0,v⟩
  have hw : w.re = 0 := rfl
  have hv' : |w.im| = v := abs_of_pos (hy.trans h)
  refine ⟨w,hw,hv'.trans_ne h.ne',?_⟩
  rw [axis hw,hv',hd,mul_zero]
  have hr : 1+2*b*(c y+Real.cos v) = 2*b*c y := by linarith only [hd]
  exact ⟨rfl,by rw [hr,hs]⟩

end
end MayerRatios.Switch
