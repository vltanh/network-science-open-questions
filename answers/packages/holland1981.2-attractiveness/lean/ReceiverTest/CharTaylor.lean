module

public import ReceiverTest.NormalWeak
public import ReceiverTest.MomentSums
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

lemma cubic_exp (u : ℝ) :
    ‖Complex.exp ((u:ℂ)*Complex.I) - (1 + (u:ℂ)*Complex.I - (u:ℂ)^2/2)‖ ≤ 4*|u|^3 := by
  rcases le_total |u| 1 with h|h
  · have h' : ‖(u:ℂ)*Complex.I‖ / ((3:ℕ).succ:ℝ) ≤ 1/2 := by
      norm_num
      linarith
    have hu := Complex.exp_bound' h'
    norm_num [sum_range_succ,Nat.factorial,mul_pow,Complex.I_sq] at hu
    convert le_trans hu (show |u|^3/6*2 ≤ 4*|u|^3 by
      linarith [show 0 ≤ |u|^3 by positivity]) using 2
    ring_nf
  apply (norm_sub_le _ _).trans
  apply (add_le_add_right (norm_sub_le _ _) _).trans
  apply (add_le_add_right (add_le_add_left (norm_add_le _ _) _) _).trans
  rw [Complex.norm_exp_ofReal_mul_I,norm_one,norm_mul,Complex.norm_I,norm_div,norm_pow]
  norm_num
  have h₂ : |u| ≤ |u|^2 := by nlinarith
  have h₃ : |u|^2 ≤ |u|^3 := by nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg |u|)]
  linarith [sq_abs u]

lemma pow_distance (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a^n - b^n‖ ≤ n * ‖a-b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a^(n+1)-b^(n+1)=(a^n-b^n)*a+b^n*(a-b) by ring,Nat.cast_succ]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow]
    have h₁ := mul_le_of_le_one_right (norm_nonneg (a^n-b^n)) ha
    have h₂ := mul_le_of_le_one_left (norm_nonneg (a-b)) (pow_le_one₀ (n := n) (norm_nonneg _) hb)
    linarith

def centeredLaw (d : ℝ) :=
  (poissonMeasure d.toNNReal).map (fun k : ℕ => D d k - phi d)

instance centered_probability (d : ℝ) : IsProbabilityMeasure (centeredLaw d) := by
  unfold centeredLaw
  infer_instance

private lemma poisson_char_series (d : ℝ) (hd : 0 < d) (t : ℝ) :
    HasSum (fun k : ℕ => (prob d k : ℂ) * Complex.exp (((t*(D d k - phi d):ℝ):ℂ)*Complex.I))
      (charFun (centeredLaw d) t) := by
  let f := fun k : ℕ => Complex.exp (((t*(D d k - phi d):ℝ):ℂ)*Complex.I)
  have h : Integrable f (poissonMeasure d.toNNReal) :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1
      (Eventually.of_forall fun k => (Complex.norm_exp_ofReal_mul_I _).le)
  unfold centeredLaw
  rw [charFun_apply_real,integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  have hs := hasSum_integral_poissonMeasure h
  simp only [Complex.real_smul,Real.coe_toNNReal _ hd.le,f,Complex.ofReal_mul] at hs
  simpa only [prob,Complex.ofReal_mul] using hs

lemma poisson_char_error (d : ℝ) (hd : 0 < d) (t C : ℝ)
    (hc : ∃ b ≤ C, HasSum (fun k : ℕ => prob d k * |D d k - phi d|^3) b) :
    ‖charFun (centeredLaw d) t - (1 - (devianceVariance d : ℂ)*(t:ℂ)^2/2)‖ ≤
      4*|t|^3*C := by
  obtain ⟨b,hb,h₃⟩ := hc
  have h₀ := Complex.hasSum_ofReal.mpr (poissonMean d hd).1
  have h₁ := Complex.hasSum_ofReal.mpr (devianceMeanSum d hd)
  have h₂ := Complex.hasSum_ofReal.mpr (devianceSquareSum d hd).1
  have h := (h₀.add (h₁.mul_right ((t:ℂ)*Complex.I))).sub
    ((h₂.mul_right ((t:ℂ)^2)).div_const 2)
  simp only [Complex.ofReal_one,Complex.ofReal_zero,zero_mul,add_zero] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*|t|^3))
  refine ((poisson_char_series d hd t).sub h).norm_le_of_bounded (h₃.mul_left (4*|t|^3)) ?_
  intro k
  let u := t*(D d k - phi d)
  have he := mul_le_mul_of_nonneg_left (cubic_exp u) (prob_nonneg d hd k)
  have hn : ‖(prob d k : ℂ)‖ = prob d k := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (prob_nonneg _ hd _)]
  rw [← hn,← norm_mul,hn] at he
  convert he using 1
  · congr 1
    unfold u
    push_cast
    ring
  · unfold u
    rw [abs_mul,mul_pow]
    ring

end ReceiverTest
