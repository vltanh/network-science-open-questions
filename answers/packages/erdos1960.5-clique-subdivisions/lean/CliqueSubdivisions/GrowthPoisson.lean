module

public import CliqueSubdivisions.GrowthBase
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.CDF

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions

namespace Growth

open Complex

/-- A reflection puts the Poisson upper tail at the closed test point x. -/
private def reflected (a b x : ℝ) : ProbabilityMeasure ℝ :=
  ⟨((poissonMeasure a.toNNReal).map (fun k : ℕ => -(Real.sqrt b)⁻¹ * (k:ℝ))).map
    (fun u => u + (b / Real.sqrt b + x)), inferInstance⟩

private lemma reflected_tail {a : ℝ} {b : ℕ} (ha : 0 ≤ a) (hb : 0 < b) (x : ℝ) :
    (reflected a b x : Measure ℝ).real (Set.Iic x) = tail a b := by
  let P := poissonMeasure a.toNNReal
  have h : 0 < Real.sqrt b := by positivity
  have he : (fun k : ℕ => -(Real.sqrt b)⁻¹ * (k:ℝ)) ⁻¹'
      ((fun u => u + ((b:ℝ) / Real.sqrt b + x)) ⁻¹' Set.Iic x) = (↑(range b) : Set ℕ)ᶜ := by
    ext k
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_compl_iff, mem_coe, mem_range, not_lt]
    rw [← Nat.cast_le (α := ℝ), neg_mul, ← div_eq_inv_mul]
    constructor <;> intro h' <;> field_simp at * <;> linarith
  have hf := sum_measureReal_preimage_singleton (μ := P) (range b) (f := id)
    (fun _ _ => MeasurableSet.of_discrete)
  simp only [Set.preimage_id, P, poissonMeasure_real_singleton, Real.coe_toNNReal _ ha] at hf
  rw [tail, hf, ← probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  dsimp only [reflected, ProbabilityMeasure.coe_mk, measureReal_def]
  have hm : Measurable (fun u => u + ((b:ℝ) / Real.sqrt b + x)) := by fun_prop
  rw [Measure.map_apply hm measurableSet_Iic,
    Measure.map_apply (measurable_of_countable _)
      (hm measurableSet_Iic), he]

private lemma reflected_char {a : ℝ} (ha : 0 ≤ a) (b x t : ℝ) :
    charFun (reflected a b x : Measure ℝ) t =
      exp ((a:ℂ) * (exp (((-t/Real.sqrt b:ℝ):ℂ) * I) - 1) +
        ((t * (b/Real.sqrt b + x):ℝ):ℂ) * I) := by
  dsimp only [reflected, ProbabilityMeasure.coe_mk]
  rw [charFun_map_add_const, charFun_map_mul_comp (measurable_of_countable _).aemeasurable,
    charFun_map_cast_poissonMeasure, Real.coe_toNNReal _ ha, ← exp_add, Real.inner_apply]
  rw [neg_mul, ← div_eq_inv_mul, neg_div, mul_comm _ t]

private lemma cubic_error {u : ℝ} (h : |u| ≤ 1) :
    ‖exp ((u:ℂ)*I) - (1 + (u:ℂ)*I - (u:ℂ)^2/2)‖ ≤ |u|^3 := by
  have h' : ‖(u:ℂ)*I‖ / ((3:ℕ).succ:ℝ) ≤ 1/2 := by
    norm_num
    linarith
  have hu := exp_bound' h'
  norm_num [sum_range_succ, Nat.factorial, mul_pow, I_sq] at hu
  convert le_trans hu (show |u|^3/6*2 ≤ |u|^3 by
    linarith [show 0 ≤ |u|^3 by positivity]) using 2
  ring_nf

private def second (s t : ℝ) :=
  (s:ℂ)^2 * (exp (((-t/s:ℝ):ℂ) * I) - 1 - ((-t/s:ℝ):ℂ) * I)

private lemma second_error {s : ℝ} (hs : 0 < s) (t : ℝ) (ht : |t| ≤ s) :
    ‖second s t - (-(t:ℂ)^2/2)‖ ≤ |t|^3/s := by
  have hu : |-t/s| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos hs, div_le_one hs]
    exact ht
  have he : second s t - (-(t:ℂ)^2/2) =
      (s:ℂ)^2 * (exp (((-t/s:ℝ):ℂ)*I) -
        (1 + ((-t/s:ℝ):ℂ)*I - ((-t/s:ℝ):ℂ)^2/2)) := by
    have hsc : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
    unfold second
    push_cast
    field_simp
    ring
  rw [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left (cubic_error hu) (sq_nonneg s)).trans_eq ?_
  rw [abs_div, abs_neg, abs_of_pos hs]
  field_simp

private lemma reflected_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (x t : ℝ) :
    charFun (reflected a b x : Measure ℝ) t =
      exp (((a/b:ℝ):ℂ) * second (Real.sqrt b) t +
        ((t * (x - (a-b)/Real.sqrt b):ℝ):ℂ) * I) := by
  rw [reflected_char ha]
  congr 1
  unfold second
  have hb' : (b:ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hs : (Real.sqrt b:ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hb).ne'
  push_cast
  rw [← ofReal_pow, Real.sq_sqrt hb.le]
  field_simp
  ring

private lemma second_limit (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) (t : ℝ) :
    Tendsto (fun n => second (s n) t) atTop (𝓝 (-(t:ℂ)^2/2)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hs.const_div_atTop (|t|^3)) (Eventually.of_forall fun n => norm_nonneg _) ?_
  filter_upwards [hs.eventually (eventually_gt_atTop 0),
    hs.eventually (eventually_ge_atTop |t|)] with n hn ht
  exact second_error hn t ht

private lemma rate_ratio (b a : ℕ → ℝ) (x : ℝ) (hb : Tendsto b atTop atTop)
    (ha : Tendsto (fun n => (a n - b n)/Real.sqrt (b n)) atTop (𝓝 x)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 1) := by
  have h := (ha.div_atTop (Real.tendsto_sqrt_atTop.comp hb)).add_const 1
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
  dsimp only [Function.comp_apply]
  rw [div_div, ← sq, Real.sq_sqrt hn.le]
  field_simp
  ring

private lemma reflected_limit (b a : ℕ → ℝ) (x : ℝ) (hb : Tendsto b atTop atTop)
    (ha : Tendsto (fun n => (a n - b n)/Real.sqrt (b n)) atTop (𝓝 x)) :
    Tendsto (fun n => reflected (a n) (b n) x) atTop
      (𝓝 (⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  have hr := rate_ratio b a x hb ha
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  have h₁ := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).mul
    (second_limit _ (Real.tendsto_sqrt_atTop.comp hb) t)
  have h₂ := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := x) |>.sub ha).const_mul t)).mul_const I
  have h := Complex.continuous_exp.continuousAt.tendsto.comp (h₁.add h₂)
  dsimp only [ProbabilityMeasure.coe_mk]
  rw [charFun_gaussianReal]
  norm_num at h ⊢
  rw [neg_div] at h
  apply h.congr'
  filter_upwards [hr.eventually_const_lt zero_lt_one, hb.eventually (eventually_gt_atTop 0)]
    with n hn hb'
  simpa only [Function.comp_apply, ofReal_div, ofReal_mul, ofReal_sub] using
    (reflected_eq ((div_pos_iff_of_pos_right hb').mp hn).le hb' x t).symm

end Growth

theorem poisson_tail_normal (b : ℕ → ℕ) (hb : Tendsto b atTop atTop)
    (a : ℕ → ℝ) (x : ℝ)
    (ha : Tendsto (fun n => (a n - b n) / Real.sqrt (b n)) atTop (𝓝 x)) :
    Tendsto (fun n => tail (a n) (b n)) atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic x))) := by
  have hb' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hb
  let ν : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have h := Growth.reflected_limit _ _ _ hb' ha
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hnull : (ν : Measure ℝ) (frontier (Set.Iic x)) = 0 := by
    dsimp only [ν, ProbabilityMeasure.coe_mk]
    rw [frontier_Iic, measure_singleton]
  have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hnull
  refine Tendsto.congr' ?_ ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hp)
  have hr := Growth.rate_ratio _ _ _ hb' ha
  filter_upwards [hr.eventually_const_lt zero_lt_one,
    hb.eventually (eventually_gt_atTop 0)] with n hn hb₀
  have hpos : 0 < (b n:ℝ) := by exact_mod_cast hb₀
  exact Growth.reflected_tail ((div_pos_iff_of_pos_right hpos).mp hn).le hb₀ x

end CliqueSubdivisions
