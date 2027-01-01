module

public import ReceiverTest.Exclusion
public import ReceiverTest.Normal

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

variable {x : Odds} {b : ℕ → ℝ} {P : Rows} [∀ n, IsProbabilityMeasure (P n)]

lemma growing_normal (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P)
    (hd : Tendsto (degree x) atTop atTop) :
    Tendsto (fittedError x P 2) atTop (𝓝 0) :=
  receiverNormal x b P hc hl hq hs id tendsto_id ⟨1,one_pos,hd.eventually_ge_atTop 1⟩
    2 (by norm_num) (varianceLimits.2.2.comp hd)

private lemma reference_interval (n : ℕ) (hn : 0 < n)
    (ha : 0 < displacement x n) :
    let a := displacement x n / Real.sqrt 2
    let e := fittedError x P 2 n + referenceError n
    2*normalCDF (a/2)-1-e ≤ referenceGap P n ∧
      referenceGap P n ≤ 2*normalCDF (a/2)-1+e := by
  intro a e
  let scale := Real.sqrt n * Real.sqrt 2
  let F := fun t => receiverCDF (P n) (n+scale*t)
  let G := fun t => chiCDF (n-1) (n+scale*t)
  have hF : cdfError F (fun t => normalCDF (t-a)) (fittedError x P 2 n) := by
    intro t
    have h := fitted_bound x P 2 n (Real.sqrt 2*t-displacement x n)
    rw [← displacement_identity,add_sub_cancel,← mul_assoc,sub_div,
      mul_div_cancel_left₀ _ (by positivity : Real.sqrt 2 ≠ 0)] at h
    exact h
  have hG : cdfError G normalCDF (referenceError n) := by
    intro t
    have h := reference_bound n (Real.sqrt 2*t)
    rw [← mul_assoc,mul_div_cancel_left₀ _ (by positivity : Real.sqrt 2 ≠ 0)] at h
    exact h
  have h₀ : 0 ≤ a := by unfold a; positivity
  obtain ⟨hu,hl⟩ := normalDistance normalCDF F G _ a _ _ (by positivity)
    h₀ normal_symm normal_deriv hF hG
  have he : kolmogorov F G = referenceGap P n :=
    kol_translate _ _ _ scale (by unfold scale; positivity)
  have hh : |F (a/2)-G (a/2)| ≤ referenceGap P n := gap_bound P n _
  have hl' := hl.trans hh
  have hu' := he.ge.trans (kol_le hu)
  unfold e
  constructor <;> linarith only [hl',hu']

lemma shifted_reference (hd : Tendsto (degree x) atTop atTop)
    (hf : Tendsto (fittedError x P 2) atTop (𝓝 0))
    {a : ℝ} (hs : Tendsto (displacement x) atTop (𝓝 a)) :
    Tendsto (referenceGap P) atTop (𝓝 (2*normalCDF (a/Real.sqrt 2/2)-1)) := by
  have he : Tendsto (fun n => fittedError x P 2 n + referenceError n) atTop (𝓝 0) := by
    simpa only [referenceError,zero_add] using hf.add chiNormal
  have h := (((normal_cont.tendsto _).comp
    ((hs.div_const (Real.sqrt 2)).div_const 2)).const_mul 2).sub_const 1
  have hlo := h.sub he
  have hup := h.add he
  rw [sub_zero] at hlo
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0,displacement_pos hd] with n hn ha
    exact (reference_interval (P := P) n hn ha).1
  · filter_upwards [eventually_gt_atTop 0,displacement_pos hd] with n hn ha
    exact (reference_interval (P := P) n hn ha).2

/-- The chi-square approximation is valid precisely beyond square root mean degree, given the score and coupling estimates. See `thm:main`. -/
theorem receiverThreshold (x : Odds) (b : ℕ → ℝ) (P : Rows) [∀ n, IsProbabilityMeasure (P n)]
    (hc : comparable x b) (hl : coupled x b P)
    (hq : scoreEstimates x b P) (hs : couplingEstimate x P) :
    Tendsto (fun n => kolmogorov (receiverCDF (P n)) (chiCDF (n-1))) atTop (𝓝 0) ↔
      Tendsto (fun n => expectedDegree (P n)/Real.sqrt n) atTop atTop := by
  rw [degree_scale hc hl]
  constructor
  · intro h
    have hd := growing_if_calibrated hc hl hq hs h
    have hs' := (normal_agreement (x := x) (k := id) tendsto_id (by norm_num : (0:ℝ) < 2)
      (growing_normal hc hl hq hs hd) h).1
    exact (displacement_iff hd).mp hs'
  · intro h
    have hd := scale_to_degree h
    have ht := shifted_reference hd (growing_normal hc hl hq hs hd) ((displacement_iff hd).mpr h)
    norm_num [normal_zero] at ht
    exact ht

end ReceiverTest
