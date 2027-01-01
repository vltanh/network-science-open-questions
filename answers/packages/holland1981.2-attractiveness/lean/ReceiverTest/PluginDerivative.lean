module

public import ReceiverTest.Expansion

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest
namespace LargeDegree

lemma derivative_le {z : ℝ} (hz : 1 ≤ z) : |deriv phi z| ≤ 9/z^2 := by
  have hz' := zero_lt_one.trans_le hz
  have hh := (poissonExpansion z hz').2
  have ht : 8/z^3 ≤ 8/z^2 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [pow_succ]
    exact le_mul_of_one_le_right (sq_nonneg _) hz
  have hs : 1/(6*z^2) ≤ 1/z^2 :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
  rw [abs_le] at hh ⊢
  rw [show (9:ℝ)/z^2 = 8/z^2 + 1/z^2 by ring]
  have h := show 0 < 1/(6*z^2) by positivity
  constructor <;> linarith only [hh,ht,hs,h]

lemma tail_lipschitz {y d a : ℝ} (ha : 1 ≤ a) (hy : a ≤ y) (hd : a ≤ d) :
    |phi y - phi d| ≤ 9/a^2 * |y-d| := by
  have ha' := zero_lt_one.trans_le ha
  have h : ∀ z ∈ Set.Ici a, DifferentiableAt ℝ phi z :=
    fun z hz => (phi_deriv z (ha'.trans_le hz)).differentiableAt
  have h' : ∀ z ∈ Set.Ici a, ‖deriv phi z‖ ≤ 9/a^2 := by
    intro z hz
    rw [Real.norm_eq_abs]
    apply (derivative_le (ha.trans hz)).trans
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ ha'.le hz 2)
  simpa only [Real.norm_eq_abs] using
    (convex_Ici a).norm_image_sub_le_of_norm_deriv_le h h' hd hy

lemma factor_one {d e C : ℝ} (hd : 0 < d) (hc : 0 < C) (hl : d ≤ C*e) (hu : e ≤ C*d) :
    1 ≤ C := by
  by_contra! he
  have he' := (mul_lt_of_lt_one_left hd he)
  have h := mul_le_mul_of_nonneg_left (hu.trans he'.le) hc.le
  exact he'.not_ge (hl.trans h)

def rate (C d n : ℝ) := 36*C^2 * (1/d + 2*C/Real.sqrt n)

lemma typical_bound {C n d e y : ℝ} (hC : 1 ≤ C) (hn : 0 < n) (hs : 2*C ≤ Real.sqrt n)
    (hd : 2*C ≤ d) (he : d ≤ C*e) (hb : |e-d| ≤ C*(d+d^2)/n)
    (hy : |y-e| ≤ d/Real.sqrt n) :
    d/(2*C) ≤ y ∧ |n*(phi y - phi d)| ≤ Real.sqrt n * rate C d n := by
  have hc := zero_lt_one.trans_le hC
  have hd₁ : 1 ≤ d := by linarith only [hC,hd]
  have hdp := zero_lt_one.trans_le hd₁
  have hr := Real.sqrt_pos.mpr hn
  have hc' : 0 < 2*C := by positivity
  have ht : d/Real.sqrt n ≤ d/(2*C) := div_le_div_of_nonneg_left hdp.le hc' hs
  have he' : 2*(d/(2*C)) ≤ e := by
    rw [← mul_div_assoc, div_le_iff₀ hc']
    linarith only [he]
  have hy' : d/(2*C) ≤ y := by linarith only [he',ht, (abs_le.mp hy).1]
  refine ⟨hy',?_⟩
  have hdd : d/(2*C) ≤ d := div_le_self hdp.le (by linarith only [hC])
  have h₁ := tail_lipschitz ((one_le_div hc').mpr hd) hy' hdd
  have hh : |y-d| ≤ d/Real.sqrt n + 2*C*d^2/n := by
    have h' : C*(d+d^2) ≤ 2*C*d^2 := by
      linarith only [mul_le_mul_of_nonneg_left (le_self_pow₀ hd₁ (by decide : 2 ≠ 0)) hc.le]
    exact (abs_sub_le _ e _).trans
      (add_le_add hy (hb.trans (div_le_div_of_nonneg_right h' hn.le)))
  rw [abs_mul, abs_of_pos hn]
  apply (mul_le_mul_of_nonneg_left h₁ hn.le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity)) hn.le).trans_eq
  unfold rate
  field_simp
  ring_nf
  rw [Real.sq_sqrt hn.le]
  ring

end LargeDegree
end ReceiverTest
