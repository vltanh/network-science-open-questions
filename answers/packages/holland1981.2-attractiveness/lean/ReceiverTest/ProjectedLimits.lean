module

public import ReceiverTest.ProjectedSeries

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

namespace Projection

private lemma step_cont (d : ℝ) (hd : 0 < d) : ContinuousAt (deriv logMean) d := by
  have h := (series_continuous logStep 0 (d+1) (by linarith)
    (logMean_deriv _ (by positivity)).2.summable).continuousAt
    (Icc_mem_nhds hd (by linarith : d < d+1))
  refine h.congr ?_
  filter_upwards [Ioi_mem_nhds hd] with x hx
  simpa only [seriesTerm,add_zero,prob] using (logMean_deriv x hx).2.tsum_eq

lemma slope_cont : ContinuousOn (deriv phi) (Set.Ioi 0) := by
  intro d hd
  change 0 < d at hd
  have h := ((logMean_deriv d hd).1.continuousAt.add
    (continuousAt_id.mul (step_cont d hd))).sub ((continuousAt_const (y := (1:ℝ))).add
      (Real.continuousAt_log hd.ne'))
  refine ContinuousAt.continuousWithinAt (((continuousAt_const (y := (2:ℝ))).mul h).congr ?_)
  filter_upwards [Ioi_mem_nhds hd] with x hx
  exact (by rw [slope_eq x hx,(count_deriv x hx).deriv]; rfl)

lemma projected_cont : ContinuousOn projectedVariance (Set.Ioi 0) :=
  variance_continuous.sub (continuousOn_id.mul (slope_cont.pow 2))

private lemma large_bound {d : ℝ} (hd : 1 ≤ d) :
    0 ≤ d * (deriv phi d)^2 ∧ d * (deriv phi d)^2 ≤ 81/d^3 := by
  have h₀ : 0 < d := by linarith
  have h₁ := (poissonExpansion d h₀).2
  have h₂ : 8/d^3 ≤ 8/d^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hd (by norm_num))
  have h₃ : |deriv phi d| ≤ 9/d^2 := by
    have h := abs_le.mp (h₁.trans h₂)
    rw [show 1/(6*d^2) = (1/6)/d^2 by ring] at h
    have h' : 0 ≤ 1/d^2 := by positivity
    rw [abs_le]
    constructor <;> simp only [div_eq_mul_inv] at h h' ⊢ <;> linarith
  refine ⟨by positivity,(mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr (h₃.trans (le_abs_self _))) h₀.le).trans_eq ?_⟩
  field_simp
  ring

lemma projected_large : Tendsto projectedVariance atTop (𝓝 2) := by
  have h : Tendsto (fun d : ℝ => d * (deriv phi d)^2) atTop (𝓝 0) :=
    squeeze_zero' ((eventually_ge_atTop (1:ℝ)).mono fun _ hd => (large_bound hd).1)
      ((eventually_ge_atTop (1:ℝ)).mono fun _ hd => (large_bound hd).2)
      ((tendsto_pow_atTop (by norm_num : (3:ℕ) ≠ 0)).const_div_atTop 81)
  unfold projectedVariance
  simpa only [sub_zero] using variance_large.sub h

lemma count_zero (k : ℕ) (hk : k < 2) : (k:ℝ) * Real.log k = 0 := by
  interval_cases k <;> simp

lemma count_small :
    Tendsto (fun d => countMoment d / d^2) (𝓝[>] (0:ℝ)) (𝓝 (Real.log 2)) := by
  simpa [Nat.factorial] using series_limit _ 2 count_zero countMoment count_sum

lemma slope_small :
    Tendsto (fun d => deriv countMoment d / d) (𝓝[>] (0:ℝ)) (𝓝 (2*Real.log 2)) := by
  have h : Tendsto (deriv logMean) (𝓝[>] (0:ℝ)) (𝓝 (Real.log 2)) := by
    simpa [logStep] using series_limit logStep 0 (by simp) (deriv logMean)
      (fun d hd => (logMean_deriv d hd).2)
  rw [two_mul]
  refine (count_small.add h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  rw [count_eq d hd,(count_deriv d hd).deriv]
  field_simp

lemma count_square (d : ℝ) (hd : 0 < d) :
    HasSum (fun k : ℕ => prob d k * (k * Real.log (k:ℝ))^2)
      (projectedVariance d/4 + (countMoment d)^2 + d*(deriv countMoment d)^2) := by
  let a := countMoment d
  let b := deriv countMoment d
  have h := ((((((residual_square d hd).div_const 4).add
    ((count_sum d hd).mul_right (2*a))).sub ((poissonMean d hd).1.mul_right (a^2))).add
    ((count_cross d hd).mul_right (2*b))).sub ((centered_count d hd).mul_right (2*a*b))).sub
      ((central_moments d hd).1.mul_right (b^2))
  dsimp only [a,b] at h
  convert h.congr_fun (g := fun k : ℕ => prob d k * (k * Real.log (k:ℝ))^2)
    (fun k => by rw [residual d hd]; ring) using 1
  ring

lemma projected_small :
    Tendsto (fun d => projectedVariance d / d^2) (𝓝[>] (0:ℝ)) (𝓝 (8*(Real.log 2)^2)) := by
  have h : Tendsto (fun d => (projectedVariance d/4 + (countMoment d)^2 +
      d*(deriv countMoment d)^2)/d^2) (𝓝[>] (0:ℝ)) (𝓝 (2*(Real.log 2)^2)) := by
    have h := series_limit (fun k : ℕ => (k * Real.log (k:ℝ))^2) 2
      (fun k hk => by rw [count_zero k hk]; norm_num) _ count_square
    convert h using 2
    norm_num [Nat.factorial]
    ring
  have h₀ : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h' := ((h.sub ((h₀.mul count_small).pow 2)).sub (h₀.mul (slope_small.pow 2))).const_mul 4
  rw [show 4 * (2 * (Real.log 2)^2 - (0 * Real.log 2)^2 - 0*(2 * Real.log 2)^2) =
    8*(Real.log 2)^2 by ring] at h'
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  field_simp
  ring

lemma known_small :
    Tendsto (fun d => devianceVariance d / (d*(Real.log d)^2)) (𝓝[>] (0:ℝ)) (𝓝 4) := by
  have h₀ : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot
  have h₂ := ((projected_small.mul h₀).mul (h₁.pow 2)).add
    ((((((slope_small.mul h₀).mul h₁).sub h₁).sub_const 1).pow 2).const_mul 4)
  norm_num only [mul_zero,zero_mul,sub_zero,zero_sub,even_two.neg_pow,one_pow,mul_one,zero_add] at h₂
  refine h₂.congr' ?_
  filter_upwards [self_mem_nhdsWithin,Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot 0)] with d hd hl
  change 0 < d at hd
  simp only [Pi.inv_apply,projectedVariance,slope_eq d hd]
  field_simp [hl.ne]
  ring

end Projection

/-- Endpoint scales and continuity of the Poisson projection. See `lem:scales`. -/
theorem projectedLimits :
    ContinuousOn (deriv phi) (Set.Ioi 0) ∧
    ContinuousOn projectedVariance (Set.Ioi 0) ∧
    Tendsto projectedVariance atTop (𝓝 2) ∧
    Tendsto (fun d => projectedVariance d / d^2) (𝓝[>] (0:ℝ)) (𝓝 (8*(Real.log 2)^2)) ∧
    Tendsto (fun d => devianceVariance d / (d*(Real.log d)^2)) (𝓝[>] (0:ℝ)) (𝓝 4) ∧
    Tendsto (fun d => countMoment d / d^2) (𝓝[>] (0:ℝ)) (𝓝 (Real.log 2)) ∧
    Tendsto (fun d => deriv countMoment d / d) (𝓝[>] (0:ℝ)) (𝓝 (2*Real.log 2)) := by
  exact ⟨Projection.slope_cont,Projection.projected_cont,Projection.projected_large,
    Projection.projected_small,Projection.known_small,Projection.count_small,Projection.slope_small⟩

end ReceiverTest
