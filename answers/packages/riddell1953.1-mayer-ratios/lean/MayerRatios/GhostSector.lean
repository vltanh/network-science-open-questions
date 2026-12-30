module

public import MayerRatios.Angular

@[expose] public section

namespace MayerRatios.Ghost

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

private lemma contraction {t s : ℝ} {z : ℂ} (ht : 1 ≤ t) (hu : t ≤ 65536)
    (hs : 0 < s) (h₁ : s ≤ 1-z.re) (h₂ : ‖z‖^2-1 ≤ s/65536) :
    ‖1 + t*z‖ < (1+t)*Real.exp (-(s/524288)) := by
  have ht₀ : 0 < t := by linarith only [ht]
  have he : ‖1 + t*z‖^2 = (1+t)^2 - 2*t*(1-z.re) + t^2*(‖z‖^2-1) := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  have h₃ : ‖1 + t*z‖^2 ≤ (1+t)^2 - t*s := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left h₁ ht₀.le,
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg t),
      mul_le_mul_of_nonneg_right hu (mul_pos ht₀ hs).le]
  have h₄ : (1+t)^2 < 262144*t := by
    linarith only [ht,mul_le_mul_of_nonneg_left hu ht₀.le]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,sq (Real.exp _),← Real.exp_add]
  refine h₃.trans_lt (lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg (1+t))))
  linarith only [mul_lt_mul_of_pos_right h₄ hs]

/-- A common angular parameter controls both parts of the binomial mixture. -/
theorem sector {t : ℝ} (ht : 1 ≤ t) (hu : t ≤ 65536)
    {z : ℂ} (hz : 1 ≤ ‖z‖) (hb : ‖z‖ < 1 + (1-z.re/‖z‖)/2^35) :
    Real.exp (-(1/524288)) * ‖z‖ < 1 ∧
      ∃ α : ℝ, 0 < α ∧ ‖z‖ < Real.exp (α*(1/16384)) ∧
        ‖1 + t*z‖ < (1+t)*Real.exp (-α) := by
  let s := (1-z.re/‖z‖)/2
  have hr : 0 < ‖z‖ := by linarith only [hz]
  have hs : 0 < s := by unfold s; linarith only [hz,hb]
  have hu' : s ≤ 1 := by
    have h := (le_div_iff₀ hr).mpr (show (-1)*‖z‖ ≤ z.re by
      simpa using (abs_le.mp (Complex.abs_re_le_norm z)).1)
    unfold s
    linarith only [h]
  have hd : ‖z‖ < 1 + s/2^34 := by unfold s; linarith only [hb]
  refine ⟨?_,s/524288,by positivity,?_,?_⟩
  · rw [Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _),mul_one]
    linarith only [hd,hu',Real.add_one_le_exp (1/524288)]
  · linarith only [hd,hs,Real.add_one_le_exp (s/524288*(1/16384))]
  apply contraction ht hu hs
  · have he : 2*s*‖z‖ = ‖z‖-z.re := by
      unfold s
      field_simp
    linarith only [hd,he,hs,mul_le_mul_of_nonneg_left hz hs.le]
  · have h₂ : ‖z‖+1 ≤ 3 := by linarith only [hd,hu']
    linarith only [mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hz),hd,hs]

end
end MayerRatios.Ghost
