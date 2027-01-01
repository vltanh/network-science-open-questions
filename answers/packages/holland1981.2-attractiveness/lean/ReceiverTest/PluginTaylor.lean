module

public import ReceiverTest.ProjectedThird

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Plugin

open Projection

private lemma mean_point (f : ℝ → ℝ) (hf : ∀ t, 0 < t → DifferentiableAt ℝ f t)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∃ t, 0 < t ∧ |t-x| ≤ |y-x| ∧ f y - f x = deriv f t * (y-x) := by
  have h {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      ∃ t ∈ Set.Ioo a b, f b - f a = deriv f t * (b-a) := by
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope f hab
      (fun z hz => (hf z (ha.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => (hf z (ha.trans hz.1)).differentiableWithinAt)
    exact ⟨t,ht,((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · obtain ⟨t,⟨ht,ht'⟩,he⟩ := h hx hxy
    exact ⟨t,hx.trans ht,by rw [abs_of_pos (sub_pos.mpr ht),abs_of_pos (sub_pos.mpr hxy)]; linarith,
      he⟩
  · exact ⟨x,hx,le_rfl,by simp⟩
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := h hy hyx
  exact ⟨t,hy.trans ht,by rw [abs_of_neg (sub_neg.mpr ht'),abs_of_neg (sub_neg.mpr hyx)]; linarith,
    by linarith⟩

private lemma step_order {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    |deriv logMean v - deriv logMean u| ≤ v-u := by
  have hv := hu.trans_le huv
  have hp (k : ℕ) : Real.exp (u-v)*prob u k ≤ prob v k := by
    rw [prob,prob,← mul_div_assoc,← mul_assoc,← Real.exp_add,
      show u-v + -u = -v by ring]
    gcongr
  have hs (k : ℕ) : 0 ≤ logStep k ∧ logStep k ≤ 1 := by
    have hx : 0 < (k:ℝ)+1 := by positivity
    have hy : 0 < (k:ℝ)+2 := by positivity
    rw [logStep,← Real.log_div hy.ne' hx.ne']
    exact ⟨Real.log_nonneg ((one_le_div hx).mpr (by linarith)),
      (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans (by
        rw [sub_le_iff_le_add,div_le_iff₀ hx]
        linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have h₁ := (logMean_deriv u hu).2
  have h₂ := (logMean_deriv v hv).2
  have h₃ : Real.exp (u-v) * deriv logMean u ≤ deriv logMean v := by
    refine hasSum_le ?_ (h₁.mul_left _) h₂
    intro k
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp k) (hs k).1
  have h₄ : Real.exp (u-v) * (1-deriv logMean u) ≤ 1-deriv logMean v := by
    refine hasSum_le ?_ ((((poissonMean u hu).1.sub h₁).mul_left _)) ((poissonMean v hv).1.sub h₂)
    intro k
    have h := mul_le_mul_of_nonneg_right (hp k) (sub_nonneg.mpr (hs k).2)
    linarith only [h]
  obtain ⟨ha,hb⟩ := step_bounds u hu
  have h₅ := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u-v)) ha).trans h₃
  have h₆ := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u-v)) (sub_nonneg.mpr hb)).trans h₄
  rw [abs_le]
  constructor <;> nlinarith

lemma step_lipschitz {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |deriv logMean y - deriv logMean x| ≤ |y-x| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact step_order hx h
  rw [abs_sub_comm,abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)]
  exact step_order hy h

lemma count_lipschitz {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |deriv countMoment y - deriv countMoment x| ≤ (2+x)*|y-x| := by
  obtain ⟨t,ht,_,he⟩ := mean_point logMean (fun z hz => (logMean_deriv z hz).1) hx hy
  have h₁ := step_bounds t ht
  have h₂ := step_bounds y hy
  have h₃ : |logMean y-logMean x| ≤ |y-x| := by
    rw [he,abs_mul,abs_of_nonneg h₁.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h₁.2
  have h₄ : |(y-x)*deriv logMean y| ≤ |y-x| := by
    rw [abs_mul,abs_of_nonneg h₂.1]
    exact mul_le_of_le_one_right (abs_nonneg _) h₂.2
  have h₅ : |x*(deriv logMean y-deriv logMean x)| ≤ x*|y-x| := by
    rw [abs_mul,abs_of_pos hx]
    exact mul_le_mul_of_nonneg_left (step_lipschitz hx hy) hx.le
  rw [(count_deriv x hx).deriv,(count_deriv y hy).deriv,abs_le]
  constructor <;> linarith only [(abs_le.mp h₃).1,(abs_le.mp h₃).2,
    (abs_le.mp h₄).1,(abs_le.mp h₄).2,(abs_le.mp h₅).1,(abs_le.mp h₅).2]

lemma count_error {d v : ℝ} (hd : 0 < d) (hv : 0 < v) :
    |countMoment v - countMoment d - deriv countMoment d * (v-d)| ≤ (2+d)*(v-d)^2 := by
  obtain ⟨t,ht,hle,he⟩ := mean_point countMoment
    (fun z hz => (count_deriv z hz).differentiableAt) hd hv
  rw [he,← sub_mul,abs_mul,← sq_abs,sq,← mul_assoc]
  gcongr
  exact (count_lipschitz hd ht).trans (mul_le_mul_of_nonneg_left hle (by positivity))

lemma phi_error {d v : ℝ} (hd : 0 < d) (hv : 0 < v) :
    |phi v - phi d - deriv phi d * (v-d)| ≤ (2*d*(2+d)+2)*((v-d)^2/d) := by
  have he : phi v - phi d - deriv phi d * (v-d) =
      2*(countMoment v-countMoment d-deriv countMoment d*(v-d)) - D d v := by
    rw [slope_eq d hd,D,Real.log_div hv.ne' hd.ne']
    unfold countMoment
    ring
  obtain ⟨hl,hu⟩ := quadratic_bounds v d hv.le hd
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg hl,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left (count_error hd hv) (by norm_num : (0:ℝ) ≤ 2))
    hu).trans_eq (by field_simp)

lemma slope_bound {d : ℝ} (hd : 0 < d) :
    d * |deriv phi d| ≤ 2 + 2*d + 6*d^2 := by
  have h := phi_bounds d hd
  have h₁ := abs_le.mp (count_bounds d hd).1
  have h₂ := abs_le.mp (count_bounds d hd).2
  rw [show d * |deriv phi d| = |d*deriv phi d| by rw [abs_mul,abs_of_pos hd],
    slope_eq d hd,abs_le]
  have he : d*Real.log d = countMoment d - phi d/2 := by unfold countMoment;ring
  constructor <;> nlinarith

end Plugin

end ReceiverTest
