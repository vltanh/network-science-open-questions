module

public import ReceiverTest.NormalMoments

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

instance chi_probability (k : ℕ) : IsProbabilityMeasure (chiLaw k) := by
  unfold chiLaw
  infer_instance

lemma chi_unit (k : ℕ) : unitValued (chiCDF k) := unit_probability (chiLaw k) Set.Iic

private lemma chi_char (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    charFun ((chiLaw (n-1)).map (fun y => (y-n)/Real.sqrt n)) t =
      (charFun ((gaussianReal 0 1).map standardizedSquare)
        ((Real.sqrt n)⁻¹*(Real.sqrt 2*t))) ^ (n-1) *
      Complex.exp (((-(1/Real.sqrt n)*t:ℝ):ℂ) * Complex.I) := by
  let P := Measure.pi fun _ : Fin (n-1) => gaussianReal 0 1
  let W (z : Fin (n-1) → ℝ) := (∑ j, standardizedSquare (z j))/Real.sqrt n
  have hf : Measurable standardizedSquare := by unfold standardizedSquare; fun_prop
  have hm : Measurable W := by unfold W; fun_prop
  have hs : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub hn,Nat.cast_one]
  have he : (chiLaw (n-1)).map (fun y => (y-n)/Real.sqrt n) =
      ((P.map W).map (fun y => Real.sqrt 2*y)).map (fun y => y + -(1/Real.sqrt n)) := by
    rw [chiLaw,Measure.map_map (by fun_prop) (by fun_prop),Measure.map_map (by fun_prop)
      (by fun_prop),Measure.map_map (by fun_prop) hm]
    congr 1
    funext z
    simp only [Function.comp_apply,W,standardizedSquare,← Finset.sum_div,
      Finset.sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hs]
    rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0)]
    ring
  rw [he,charFun_map_add_const,charFun_map_mul,Real.inner_apply]
  unfold P W
  rw [char_product_sum _ _ hf,div_eq_inv_mul]

lemma chi_char_limit (t : ℝ) :
    Tendsto (fun n : ℕ => charFun ((chiLaw (n-1)).map (fun y => (y-n)/Real.sqrt n)) t) atTop
      (𝓝 (Complex.exp (-((2:ℝ):ℂ) * (t:ℂ)^2/2))) := by
  let ν := (gaussianReal 0 1).map standardizedSquare
  let w (n : ℕ) := charFun ν ((Real.sqrt n)⁻¹*(Real.sqrt 2*t))
  have hf : Measurable standardizedSquare := by unfold standardizedSquare; fun_prop
  have hsq : ((Real.sqrt 2:ℝ):ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have pow : Tendsto (fun n => (w n)^n) atTop
      (𝓝 (Complex.exp (-((2:ℝ):ℂ) * (t:ℂ)^2/2))) := by
    have hc := tendsto_charFun_inv_sqrt_mul_pow hf.aemeasurable
      square_moments.1 square_moments.2 (Real.sqrt 2*t)
    rw [Complex.ofReal_mul,mul_pow,hsq] at hc
    simpa only [Complex.ofReal_ofNat,neg_mul] using hc
  have h₀ : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hw : Tendsto w atTop (𝓝 1) := by
    have h := (continuous_charFun (μ := ν)).continuousAt.tendsto.comp (h₀.mul_const (Real.sqrt 2*t))
    simpa [w,Function.comp_def] using h
  have he : Tendsto (fun n : ℕ => Complex.exp (((-(1/Real.sqrt n)*t:ℝ):ℂ)*Complex.I)) atTop
      (𝓝 1) := by
    have h := ((Complex.continuous_ofReal.tendsto _).comp (h₀.neg.mul_const t)).mul_const Complex.I
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp h
  have ht := (pow.div hw one_ne_zero).mul he
  rw [div_one,mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1,hw.eventually_ne one_ne_zero] with n hn hw'
  rw [chi_char n hn t]
  change w n ^ n / w n * _ = w n ^ (n-1) * _
  rw [pow_sub₀ _ hw' hn,pow_one,div_eq_mul_inv]

/-- The centered sum of independent Gaussian squares converges uniformly to its normal reference. See `eq:reference`. -/
theorem chiNormal :
    Tendsto (fun n : ℕ => kolmogorov (fun t => chiCDF (n-1) (n + Real.sqrt n*t))
      (fun t => normalCDF (t/Real.sqrt 2))) atTop (𝓝 0) := by
  have h := normal_cdf_of_char (fun n => chiLaw (n-1)) (fun _ y => y)
    (fun n => n) (fun n => Real.sqrt n) 2 (fun _ => measurable_id)
    (fun _ => Real.sqrt_nonneg _) ((eventually_gt_atTop 0).mono fun n hn =>
      by exact Real.sqrt_pos.mpr (by exact_mod_cast hn))
    (by norm_num) chi_char_limit
  exact h

end ReceiverTest
