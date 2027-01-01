module

public import ReceiverTest.PoissonNormal

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Projection

private lemma char_series (X : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (t : ℝ) :
    HasSum (fun k : ℕ => (prob d k : ℂ) * Complex.exp (((t*X k:ℝ):ℂ)*Complex.I))
      (charFun ((poissonMeasure d.toNNReal).map X) t) := by
  let f := fun k : ℕ => Complex.exp (((t*X k:ℝ):ℂ)*Complex.I)
  have h : Integrable f (poissonMeasure d.toNNReal) :=
    Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable 1
      (Eventually.of_forall fun k => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [charFun_apply_real,integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  have hs := hasSum_integral_poissonMeasure h
  simp only [Complex.real_smul,Real.coe_toNNReal _ hd.le,f,Complex.ofReal_mul] at hs
  simpa only [prob,Complex.ofReal_mul] using hs

private lemma char_error (X : ℕ → ℝ) (d : ℝ) (hd : 0 < d) (v t C : ℝ)
    (h₁ : HasSum (fun k => prob d k * X k) 0)
    (h₂ : HasSum (fun k => prob d k * (X k)^2) v)
    (hc : ∃ b ≤ C, HasSum (fun k => prob d k * |X k|^3) b) :
    ‖charFun ((poissonMeasure d.toNNReal).map X) t - (1 - (v:ℂ)*(t:ℂ)^2/2)‖ ≤
      4*|t|^3*C := by
  obtain ⟨b,hb,h₃⟩ := hc
  have h₀ := Complex.hasSum_ofReal.mpr (poissonMean d hd).1
  have h := (h₀.add ((Complex.hasSum_ofReal.mpr h₁).mul_right ((t:ℂ)*Complex.I))).sub
    (((Complex.hasSum_ofReal.mpr h₂).mul_right ((t:ℂ)^2)).div_const 2)
  simp only [Complex.ofReal_one,Complex.ofReal_zero,zero_mul,add_zero] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*|t|^3))
  refine ((char_series X d hd t).sub h).norm_le_of_bounded (h₃.mul_left (4*|t|^3)) ?_
  intro k
  let u := t*X k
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

private lemma scale_error {n v c C A s t : ℝ} (hn : 0 < n)
    (hc : 0 < c) (hC : 0 < C) (ha : 0 < A) (hs : 0 < s) (hv : c*A*s^2 ≤ v) :
    n * (4*|t/(Real.sqrt n*Real.sqrt v)|^3 * (C*A*s^3)) ≤
      4*|t|^3*C/(Real.sqrt c)^3 / Real.sqrt (n*A) := by
  have h₁ : 0 < v := lt_of_lt_of_le (by positivity) hv
  have h₂ : Real.sqrt c * Real.sqrt A * s ≤ Real.sqrt v := by
    simpa only [Real.sqrt_mul (mul_pos hc ha).le,Real.sqrt_mul hc.le,Real.sqrt_sq hs.le]
      using Real.sqrt_le_sqrt hv
  rw [abs_div,abs_of_pos (by positivity : 0 < Real.sqrt n * Real.sqrt v)]
  calc
    _ ≤ n * (4*(|t|/(Real.sqrt n*(Real.sqrt c*Real.sqrt A*s)))^3 * (C*A*s^3)) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul hn.le]
      have h₃ := Real.sq_sqrt hn.le
      have h₄ := Real.sq_sqrt ha.le
      field_simp
      rw [h₃,h₄]
      ring

lemma product_error (n : ℕ) (hn : 0 < (n:ℝ)) (t : ℝ) (ht : t^2 ≤ 2*n)
    (X : ℕ → ℝ) (d v c C A s : ℝ) (hd : 0 < d)
    (hc : 0 < c) (hC : 0 < C) (ha : 0 < A) (hs : 0 < s) (hv : c*A*s^2 ≤ v)
    (h₁ : HasSum (fun k => prob d k * X k) 0)
    (h₂ : HasSum (fun k => prob d k * (X k)^2) v)
    (h₃ : ∃ b ≤ C*A*s^3, HasSum (fun k => prob d k * |X k|^3) b) :
    ‖charFun ((poissonRow n d).map (fun Y => (∑ j, X (Y j))/(Real.sqrt n*Real.sqrt v))) t -
      (1 + (-(1:ℂ)*(t:ℂ)^2/2)/n)^n‖ ≤
      4*|t|^3*C/(Real.sqrt c)^3 / Real.sqrt (n*A) := by
  have hv' : 0 < v := lt_of_lt_of_le (by positivity) hv
  let u := t/(Real.sqrt n * Real.sqrt v)
  have hu : v * u^2 = t^2/n := by
    unfold u
    rw [div_pow,mul_pow,Real.sq_sqrt hn.le,Real.sq_sqrt hv'.le]
    field_simp
  have he : 1 + (-(1:ℂ)*(t:ℂ)^2/2)/n = (1 - (v:ℂ)*(u:ℂ)^2/2) := by
    rw [← Complex.ofReal_pow u,← Complex.ofReal_mul,hu]
    push_cast
    ring
  have hw : ‖(1:ℂ) - (v:ℂ)*(u:ℂ)^2/2‖ ≤ 1 := by
    rw [show (1:ℂ)-(v:ℂ)*(u:ℂ)^2/2 = ((1-v*u^2/2:ℝ):ℂ) by push_cast;ring,
      Complex.norm_real,Real.norm_eq_abs,hu,abs_le]
    have h' : t^2/n ≤ 2 := (div_le_iff₀ hn).mpr ht
    constructor <;> linarith [show 0 ≤ t^2/n by positivity]
  rw [he,poissonRow,char_product_sum _ X (measurable_of_countable _) n _ _]
  exact (pow_distance _ _ (norm_charFun_le_one _) hw n).trans
    ((mul_le_mul_of_nonneg_left (char_error X d hd v u _ h₁ h₂ h₃) hn.le).trans
      (scale_error hn hc hC ha hs hv))

end Projection

end ReceiverTest
