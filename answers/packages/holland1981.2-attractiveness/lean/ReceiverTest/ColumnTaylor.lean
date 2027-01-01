module

public import ReceiverTest.ColumnSmooth

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace ColumnCenter

private lemma lipschitz_local {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    {a b x y C : ℝ} (hb : ∀ z, |z-a| ≤ b → |f' z| ≤ C)
    (hx : |x-a| ≤ b) (hy : |y-a| ≤ b) :
    |f y - f x| ≤ C * |y-x| := by
  have hm (z) : z ∈ Set.Icc (a-b) (a+b) ↔ |z-a| ≤ b := by
    rw [Set.mem_Icc,abs_le]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (a-b) (a+b)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := f') (C := C) (fun z _ => (hf z).hasDerivWithinAt)
      (fun z hz => by rw [Real.norm_eq_abs];exact hb z ((hm z).mp hz))
      ((hm x).mpr hx) ((hm y).mpr hy)

lemma bend_bound {d : ℝ} (hd : 0 < d) (z : ℝ) :
    |extendedBend d z| ≤ 4*|z|/d^2 := by
  let u := clipAt d z
  have hu : -d/2 ≤ u := le_max_left _ _
  have hv : |u| ≤ |z| := by
    unfold u clipAt
    rw [min_def,max_def]
    split_ifs <;> rw [abs_le] <;>
      constructor <;> linarith [abs_nonneg z,le_abs_self z,neg_le_abs z]
  have hp : 0 < d+u := by linarith
  change |2*(1/(d+u)-1/d)| ≤ _
  rw [show 2*(1/(d+u)-1/d) = -2*u/((d+u)*d) by field_simp; ring,
    abs_div,abs_mul,abs_of_pos (mul_pos hp hd)]
  norm_num
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hv hd.le, mul_le_mul_of_nonneg_right hu (abs_nonneg z)]

lemma slope_change {d : ℝ} (hd : 0 < d) (s x : ℝ) :
    |extendedSlope d x - extendedSlope d s| ≤ 4*(|s|+|x-s|)/d^2 * |x-s| := by
  refine lipschitz_local (derivative_two hd) (a := s) (b := |x-s|) ?_ (by simp) le_rfl
  intro y hy
  apply le_trans (bend_bound hd y)
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h : |y| ≤ |y-s|+|s| := by simpa using abs_add_le (y-s) s
  linarith

lemma slope_bound {d : ℝ} (hd : 0 < d) (z : ℝ) :
    |extendedSlope d z| ≤ 4*z^2/d^2 := by
  have h₀ : extendedSlope d 0 = 0 := by
    rw [slope_inner (by simp;linarith)]
    simp [slopeAt,div_self hd.ne']
  have h := slope_change hd 0 z
  rw [h₀,sub_zero,abs_zero,sub_zero,zero_add] at h
  exact h.trans_eq (by rw [div_mul_eq_mul_div,mul_assoc,← sq,sq_abs])

lemma remainder_bound {d : ℝ} (hd : 0 < d) (z : ℝ) :
    |extendedRem d z| ≤ 4*|z|^3/d^2 := by
  have h₀ : extendedRem d 0 = 0 := by
    rw [extendedRem_inner (by simp;linarith)]
    simp [rem,D,div_self hd.ne']
  have h₁ (y : ℝ) (hy : |y-0| ≤ |z|) : |extendedSlope d y| ≤ 4*z^2/d^2 := by
    rw [sub_zero] at hy
    apply le_trans (slope_bound hd y)
    gcongr 4 * ?_ / _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h := lipschitz_local (derivative hd) h₁ (x := 0) (y := z) (by simp) (by simp)
  rw [h₀,sub_zero,sub_zero] at h
  exact h.trans_eq (by rw [div_mul_eq_mul_div,mul_assoc,pow_succ |z| 2,sq_abs])

lemma linear_error {d : ℝ} (hd : 0 < d) (s u v : ℝ) :
    |extendedRem d (s+u) - extendedRem d (s+v) - extendedSlope d s*(u-v)| ≤
      4/d^2 * (|s|+(|u|+|v|)) * (|u|+|v|) * |u-v| := by
  let F := fun x => extendedRem d x - extendedSlope d s*x
  have hf (x) : HasDerivAt F (extendedSlope d x - extendedSlope d s) x := by
    have h := (derivative hd x).sub ((hasDerivAt_id' x).const_mul (extendedSlope d s))
    rw [mul_one] at h
    exact h
  let B := |u|+|v|
  have h₁ (x) (hx : |x-s| ≤ B) :
      |extendedSlope d x - extendedSlope d s| ≤ 4/d^2 * (|s|+B) * B := by
    apply le_trans (slope_change hd s x)
    rw [← div_mul_eq_mul_div]
    gcongr
  have h := lipschitz_local hf h₁ (x := s+v) (y := s+u)
    (by simp [B]) (by simp [B])
  rw [show s+u-(s+v) = u-v by ring] at h
  convert h using 2
  unfold F
  ring

lemma flip_square {d p : ℝ} (hd : 0 < d) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (s x : ℝ) (hx : x = 0 ∨ x = 1) :
    (extendedRem d (s+(x-p)) - extendedRem d (s-p))^2 ≤
      (256/d^4)*((1+|s|^4)*x) := by
  rcases hx with rfl|rfl
  · simp [sub_eq_add_neg]
  have h₁ (z) (hz : |z-s| ≤ 1) : |extendedSlope d z| ≤ 4*(1+|s|)^2/d^2 := by
    apply le_trans (slope_bound hd z)
    have h₂ : |z| ≤ 1+|s| := by
      have h : |z| ≤ |z-s|+|s| := by simpa using abs_add_le (z-s) s
      linarith
    gcongr 4 * ?_ / _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg z) h₂ 2
  have h₂ := lipschitz_local (derivative hd) h₁ (x := s-p) (y := s+(1-p))
    (by rw [abs_le];constructor <;> linarith)
    (by rw [abs_le];constructor <;> linarith)
  rw [show s+(1-p)-(s-p)=1 by ring, abs_one, mul_one] at h₂
  have h₃ : (1+|s|)^4 ≤ 16*(1+|s|^4) := by
    rcases le_total |s| 1 with h|h
    · have h' := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|s|) (by linarith : 1+|s| ≤ 2) 4
      linarith [show 0 ≤ |s|^4 by positivity]
    · have h' := pow_le_pow_left₀ (by positivity : 0 ≤ 1+|s|) (by linarith : 1+|s| ≤ 2*|s|) 4
      linarith
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₄
  apply le_trans h₄
  field_simp
  linarith

end ColumnCenter

end ReceiverTest
