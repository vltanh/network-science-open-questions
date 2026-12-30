module

public import MayerRatios.SmoothDefs

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Peaks

variable {u v : Jets} {l r c h X C : ℝ} {s w : ℂ}

namespace Tilt

lemma density_int (hu : Density u) : Integrable (fun t => u 0 t) := by
  by_contra hn
  have h := hu.mass
  rw [integral_undef hn] at h
  exact zero_ne_one h

lemma avg_int (hu : Density u) (s : ℂ) :
    Integrable (fun t : ℝ => (u 0 t : ℂ) * Complex.exp ((t:ℂ)* -s)) := by
  have hc : Continuous (fun t : ℝ => (u 0 t : ℂ) * Complex.exp ((t:ℂ)* -s)) := by fun_prop
  apply (hc.continuousOn.integrableOn_compact (isCompact_Icc (a := (1:ℝ))
    (b := 2))).integrable_of_forall_notMem_eq_zero
  intro x hx
  simp [hu.support 0 x hx]

lemma avg_bound (hu : Density u) (hl : Located u l r) {a : ℂ} {δ : ℝ}
    (h : ∀ t ∈ Set.Icc l r, ‖Complex.exp ((t:ℂ)* -s) - a‖ ≤ δ) :
    ‖average u s - a‖ ≤ δ := by
  let U := fun t => (u 0 t:ℂ)
  have he : (∫ t, U t * a) = a := by
    rw [integral_mul_const]
    unfold U
    rw [integral_complex_ofReal,hu.mass,Complex.ofReal_one,one_mul]
  have hi := density_int hu
  have hi' : Integrable U :=
    Complex.ofRealCLM.integrable_comp hi
  conv_lhs => arg 1; rhs; rw [← he]
  rw [average,← integral_sub (avg_int hu s) (hi'.mul_const _)]
  have he' : (∫ t, u 0 t * δ) = δ := by rw [integral_mul_const,hu.mass,one_mul]
  conv_rhs => rw [← he']
  apply norm_integral_le_of_norm_le (hi.mul_const δ)
  refine Eventually.of_forall fun t => ?_
  change ‖(u 0 t:ℂ)*_ - (u 0 t:ℂ)*a‖ ≤ _
  rw [← mul_sub,norm_mul,Complex.norm_of_nonneg (hu.nonneg _)]
  by_cases ht : t ∈ Set.Icc l r
  · exact mul_le_mul_of_nonneg_left (h t ht) (hu.nonneg _)
  simp [hl t ht]

lemma back (hu : Density u) (hl : Located u (1+2*h) 2)
    (hh : 0 < h) (hx : 0 ≤ X) (hw : 0 ≤ w.re) :
    ‖average u (X+w)‖ ≤ tiny h X * scale h X := by
  rw [← sub_zero (average _ _)]
  apply avg_bound hu hl
  intro t ht
  rw [sub_zero,Complex.norm_exp,tiny,scale,← Real.exp_add,Real.exp_le_exp]
  simp only [Complex.mul_re,Complex.ofReal_im,Complex.neg_re,Complex.add_re,
    Complex.ofReal_re,zero_mul,sub_zero]
  linarith only [mul_nonneg (show 0 ≤ t by linarith [ht.1]) hw,mul_le_mul_of_nonneg_right ht.1 hx]

lemma bump (hu : Density u) (hl : Located u c (c+1/X^2))
    (hc : 0 ≤ c) (hC : 0 < C) (hx : 1+C ≤ X)
    (hw : 0 ≤ w.re) (hw' : ‖w‖ ≤ C*X) :
    ‖average u (X+w) - Complex.exp ((c:ℂ) * -(X+w))‖ ≤
      Real.exp (-c*X) * (2*((1+C)/X)) := by
  have hx₀ : 0 < X := by linarith only [hC,hx]
  apply avg_bound hu hl
  intro t ht
  have h₀ : 0 ≤ t-c := sub_nonneg.mpr ht.1
  have h₁ : t-c ≤ 1/X^2 := by linarith only [ht.2]
  have h₂ : ‖(X:ℂ)+w‖ ≤ (1+C)*X := by
    have hi := norm_add_le (X:ℂ) w
    rw [Complex.norm_of_nonneg hx₀.le] at hi
    linarith only [hi,hw']
  have h₃ : ‖((t-c:ℝ):ℂ) * -(X+w)‖ ≤ (1+C)/X := by
    rw [norm_mul,Complex.norm_of_nonneg h₀,norm_neg]
    refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have h₄ : ‖Complex.exp ((c:ℂ) * -(X+w))‖ ≤ Real.exp (-c*X) := by
    rw [Complex.norm_exp,Real.exp_le_exp]
    simp only [Complex.mul_re,Complex.ofReal_im,Complex.neg_re,Complex.add_re,
      Complex.ofReal_re,zero_mul,sub_zero]
    linarith only [mul_nonneg hc hw]
  rw [show (t:ℂ) * -(X+w) = (c:ℂ) * -(X+w) + ((t-c:ℝ):ℂ) * -(X+w) by
    push_cast; ring,Complex.exp_add,← mul_sub_one,norm_mul]
  refine mul_le_mul h₄ ?_ (norm_nonneg _) (Real.exp_pos _).le
  exact (Complex.norm_exp_sub_one_le (h₃.trans ((div_le_one hx₀).mpr hx))).trans
    (mul_le_mul_of_nonneg_left h₃ zero_le_two)

lemma combine (u v : Jets) {h X : ℝ} (hu : Density u)
    (ha : Density (rescale v (1+h) (X^2))) (hb : Density (rescale v 1 (X^2))) (s : ℂ) :
    average (addPair u v h X) s =
      (total h X:ℂ)⁻¹ * (average u s +
        (tiny h X:ℂ) * average (rescale v (1+h) (X^2)) s +
        (tiny (3*h) X:ℂ) * average (rescale v 1 (X^2)) s) := by
  simp only [average,addPair,Pi.smul_apply,Pi.add_apply,smul_apply,
    add_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_add,add_mul,mul_assoc]
  rw [integral_const_mul,integral_add,integral_add,integral_const_mul,integral_const_mul]
  · exact avg_int hu s
  · exact (avg_int ha s).const_mul _
  · exact (avg_int hu s).add ((avg_int ha s).const_mul _)
  exact (avg_int hb s).const_mul _

end Tilt

end
end MayerRatios.Sector.Smooth
