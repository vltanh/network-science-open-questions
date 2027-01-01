module

public import Entrance.Swap
public import Mathlib.Probability.Distributions.Exponential

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace Entrance

namespace Fluctuation

open ProbabilityTheory

variable {n : ℕ} {x y : Row n} {q s : ℝ}

abbrev marginals (y : Row n) := fun i => expMeasure (y i)

abbrev clocks (y : Row n) := Measure.pi (marginals y)

theorem is_prob (hy : ∀ i, 0 < y i) : IsProbabilityMeasure (clocks y) := by
  let : ∀ i, IsProbabilityMeasure (marginals y i) := fun i => isProbabilityMeasure_expMeasure (hy i)
  infer_instance

private theorem exp_tail {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) :
    (expMeasure r).real (Set.Ioi u) = Real.exp (-(r*u)) := by
  let : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    cdf_expMeasure_eq hr, ite_eq_left hu]
  ring

theorem joint_survival (hy : ∀ i, 0 < y i) (D : Finset (Fin n)) (w : Row n)
    (hw : ∀ i ∈ D, 0 ≤ w i) :
    (clocks y).real {a | ∀ i ∈ D, w i < a i} = Real.exp (-(∑ i ∈ D, y i * w i)) := by
  let : ∀ i, IsProbabilityMeasure (marginals y i) := fun i => isProbabilityMeasure_expMeasure (hy i)
  have he : {a : Row n | ∀ i ∈ D, w i < a i} =
      (↑D : Set (Fin n)).pi (fun i => Set.Ioi (w i)) := rfl
  rw [he, measureReal_def, clocks, Measure.pi_pi_finset, ENNReal.toReal_prod,
    ← sum_neg_distrib, Real.exp_sum]
  exact prod_congr rfl fun i hi => exp_tail (hy i) (hw i hi)

theorem service_ties_null (hx : ∀ i, 0 < x i) (hq : 0 < q) (s : ℝ) :
    ∀ᵐ a ∂clocks (fun i => q*x i), avoidsEnds x q s a := by
  let y := fun i => q*x i
  let : ∀ i, IsProbabilityMeasure (marginals y i) :=
    fun i => isProbabilityMeasure_expMeasure (mul_pos hq (hx i))
  let : ∀ i, NullSingletonClass (marginals y i) := fun i =>
    ⟨fun z => withDensity_absolutelyContinuous volume (gammaPDF 1 (y i))
      (measure_singleton z)⟩
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro S
  rw [ae_iff]
  simp only [not_not]
  exact Measure.pi_hyperplane (marginals y) i _

private theorem survive_one (hy : ∀ i, 0 < y i) (i : Fin n) {u : ℝ} (hu : 0 ≤ u) :
    (clocks y).real {a | u < a i} = Real.exp (-(y i*u)) := by
  simpa using joint_survival hy {i} (fun _ => u) (fun _ _ => hu)

private theorem arrive_one (hy : ∀ i, 0 < y i) (i : Fin n) {u : ℝ} (hu : 0 ≤ u) :
    (clocks y).real {a | a i ≤ u} = 1 - Real.exp (-(y i*u)) := by
  let : IsProbabilityMeasure (clocks y) := is_prob hy
  have he : {a : Row n | a i ≤ u} = {a : Row n | u < a i}ᶜ := by ext; simp
  rw [he, probReal_compl_eq_one_sub (measurableSet_lt measurable_const (measurable_pi_apply _)),
    survive_one hy _ hu]

private theorem indicator {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Ω → Prop) [DecidablePred P] (hm : MeasurableSet {a | P a}) (c : ℝ) :
    Integrable (fun a => if P a then c else 0) μ ∧
    (∫ a, (if P a then c else 0) ∂μ) = μ.real {a | P a} * c := by
  have he : (fun a => if P a then c else 0) = {a | P a}.indicator (fun _ => c) := by
    funext a
    by_cases h : P a <;> simp [h]
  rw [he]
  exact ⟨(integrable_const _).indicator hm, integral_indicator_const _ hm⟩

theorem mean_work (hy : ∀ i, 0 < y i) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun a => work y a u) (clocks y) ∧
    (∫ a, work y a u ∂clocks y) = ∑ i, y i * (1-Real.exp (-(u*y i))) := by
  let : IsProbabilityMeasure (clocks y) := is_prob hy
  have hi := fun i : Fin n => indicator (clocks y) (fun a => a i ≤ u)
    (measurableSet_le (measurable_pi_apply i) measurable_const) (y i)
  simp only [work, marked, sum_filter]
  refine ⟨integrable_finsetSum _ (fun i _ => (hi i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hi i).1)]
  apply sum_congr rfl
  intro i _
  rw [(hi i).2, arrive_one hy i hu, mul_comm u, mul_comm]

private theorem high_cost {r : ℝ} (h : 0 < r) :
    Real.exp (-(r*(1/2))) * r^2 ≤ 2*r := by
  rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r*(1/2))) h.le, h]

private theorem cost (hy : ∀ i, 0 < y i) (i : Fin n) :
    Integrable (fun a => (small y a i)^2 + (large y a i)^2) (clocks y) ∧
    (∫ a, ((small y a i)^2 + (large y a i)^2) ∂clocks y) ≤ 2 * (y i * (min (y i) 1)^2) := by
  let : IsProbabilityMeasure (clocks y) := is_prob hy
  by_cases h : y i ≤ 1
  · have he : (fun a => (small y a i)^2 + (large y a i)^2) =
        (fun a => if a i ≤ 2 then (y i)^2 else 0) := by
      funext a
      simp [small, large, h, not_lt.mpr h, ite_pow]
    have hm := indicator (clocks y) (fun a => a i ≤ 2)
      (measurableSet_le (measurable_pi_apply i) measurable_const) ((y i)^2)
    rw [he, min_eq_left h]
    refine ⟨hm.1, ?_⟩
    rw [hm.2, arrive_one hy i (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (y i*2)) (sq_nonneg (y i))]
  · have ht := lt_of_not_ge h
    have he : (fun a => (small y a i)^2 + (large y a i)^2) =
        (fun a => if 1/2 < a i then (y i)^2 else 0) := by
      funext a
      simp [small, large, h, ht, ite_pow]
    have hm := indicator (clocks y) (fun a => 1/2 < a i)
      (measurableSet_lt measurable_const (measurable_pi_apply i)) ((y i)^2)
    rw [he, min_eq_right ht.le]
    refine ⟨hm.1, ?_⟩
    rw [hm.2, survive_one hy i (by norm_num), one_pow, mul_one]
    exact high_cost (hy i)

theorem mean_budget (hy : ∀ i, 0 < y i) :
    Integrable (budget y) (clocks y) ∧ (∫ a, budget y a ∂clocks y) ≤ 2 * size y := by
  have he : budget y = fun a => ∑ i, ((small y a i)^2 + (large y a i)^2) := by
    funext a
    rw [budget, sum_add_distrib]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => (cost hy i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (cost hy i).1), size, mul_sum]
  exact sum_le_sum fun i _ => (cost hy i).2

end Fluctuation

end Entrance
