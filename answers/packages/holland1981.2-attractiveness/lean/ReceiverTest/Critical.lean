module

public import ReceiverTest.Threshold

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

private lemma reference_scale :
    Tendsto (fun n : ℕ => Real.sqrt (2*((n:ℝ)-1))/Real.sqrt n) atTop (𝓝 (Real.sqrt 2)) := by
  have h := tendsto_natCast_atTop_atTop.const_div_atTop (2:ℝ)
  have hh := (Real.continuous_sqrt.tendsto _).comp (h.const_sub 2)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 0 < (n:ℝ) := by linarith
  rw [Function.comp_apply,← Real.sqrt_div (by nlinarith : 0 ≤ 2*((n:ℝ)-1))]
  congr 1
  field_simp

private lemma critical_cdf {x : Odds} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]
    (hf : Tendsto (fittedError x P 2) atTop (𝓝 0))
    {c : ℝ} (hs : Tendsto (displacement x) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => kolmogorov
      (fun t => receiverCDF (P n) ((n:ℝ)-1 + Real.sqrt (2*((n:ℝ)-1))*t))
      (fun t => normalCDF (t-c/Real.sqrt 2))) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun t => t-c/Real.sqrt 2) atBot atBot := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atBot_add_const_right atBot (-(c/Real.sqrt 2)) tendsto_id
  have h₂ : Tendsto (fun t => t-c/Real.sqrt 2) atTop atTop := by
    simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-(c/Real.sqrt 2)) tendsto_id
  refine kol_of_pointwise (fun _ _ => receiver_unit _ _) (fun _ => normal_unit _) ?_
    (fun _ _ hab => normal_strict.monotone (sub_le_sub_right hab _))
    (normal_cont.comp (continuous_id.sub continuous_const)) (normal_limits.1.comp h₁)
    (normal_limits.2.comp h₂) ?_
  · intro n a b hab
    refine measureReal_mono ?_
    intro ω hω
    exact le_trans hω (add_le_add_right (mul_le_mul_of_nonneg_left hab (Real.sqrt_nonneg _)) _)
  intro t
  let z := fun n : ℕ => (Real.sqrt (2*((n:ℝ)-1))/Real.sqrt n)*t - 1/Real.sqrt n - displacement x n
  have hz : Tendsto (fun n => z n / Real.sqrt 2) atTop (𝓝 (t-c/Real.sqrt 2)) := by
    have h := (((reference_scale.mul_const t).sub (sqrt_growth.const_div_atTop 1)).sub hs).div_const
      (Real.sqrt 2)
    rw [sub_zero,sub_div,mul_div_cancel_left₀ _ (by positivity : Real.sqrt 2 ≠ 0)] at h
    exact h
  apply ((normal_cont.tendsto _).comp hz).congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hf
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < Real.sqrt n := by positivity
  have he : (n:ℝ)*phi (degree x n) + Real.sqrt n * z n =
      (n:ℝ) - 1 + Real.sqrt (2*((n:ℝ)-1))*t := by
    rw [← displacement_identity]
    unfold z
    rw [add_sub_cancel,mul_sub,mul_div_cancel₀ _ hp.ne',← mul_assoc,mul_div_cancel₀ _ hp.ne']
    ring
  have h := fitted_bound x P 2 n (z n)
  rw [he] at h
  rw [dist_comm,Real.dist_eq]
  exact h

/-- At every positive critical scale the score and coupling estimates give the displaced normal limit and the exact limiting Kolmogorov distance. See `ext:critical`. -/
theorem criticalLaw (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P)
    (a : ℝ) (ha : 0 < a)
    (hlim : Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => kolmogorov
      (fun t => receiverCDF (P n) ((n:ℝ)-1 + Real.sqrt (2*((n:ℝ)-1))*t))
      (fun t => normalCDF (t-1/(6*Real.sqrt 2*a)))) atTop (𝓝 0) ∧
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop
      (𝓝 (2*normalCDF (1/(12*Real.sqrt 2*a))-1)) := by
  have hd := critical_scale hc hl ha hlim
  have hg := critical_to_degree ha hd
  have hf := growing_normal hc hl hq hs hg
  have hz : Tendsto (displacement x) atTop (𝓝 (1/(6*a))) := by
    have h := (bias_coefficient hg).div hd ha.ne'
    rw [div_div] at h
    refine h.congr' ?_
    filter_upwards [hg.eventually_gt_atTop 0,eventually_gt_atTop 0] with n hn hi
    exact (displacement_ratio hn hi).symm
  have h₁ := critical_cdf hf hz
  have h₂ := shifted_reference hg hf hz
  rw [show 1/(6*a)/Real.sqrt 2 = 1/(6*Real.sqrt 2*a) by ring] at h₁
  rw [show 1/(6*a)/Real.sqrt 2/2 = 1/(12*Real.sqrt 2*a) by ring] at h₂
  exact ⟨h₁,h₂⟩

end ReceiverTest
