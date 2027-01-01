module

public import Entrance.ForwardScheme
public import Entrance.ForwardExcursions
public import Entrance.ForwardTransfer

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Forward

open Estimates

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → ℝ → ℝ} {t : ℝ}

lemma pair_risk (A : GraphArray) (n : ℕ) (S : Scheme t) (j l : ℕ) :
    experiment A n (fun _ Y => delta (S.approx j Y) (S.approx l Y)) ≤
      risk A n (S.T j) (S.k j) + risk A n (S.T l) (S.k l) := by
  unfold risk experiment
  rw [← sum_add_distrib]
  refine sum_le_sum fun G _ => ?_
  have h₁ := delta_int (row_pos A n G) (S.pos j) (S.k j)
  have h₂ := delta_int (row_pos A n G) (S.pos l) (S.k l)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ ((A.edges n).1 G)
  exact (integral_mono_of_nonneg (Eventually.of_forall fun a => delta_nonneg _ _) (h₁.add h₂)
    (Eventually.of_forall fun a => delta_triangle _ _ _)).trans_eq (integral_add h₁ h₂)

lemma pair_average (H : SamplingLaw μ M t) (S : Scheme t) (j l : ℕ) :
    (∫ ω, delta (S.approx j (M ω)) (S.approx l (M ω)) ∂μ) ≤ 5 * tol j + 5 * tol l := by
  obtain ⟨A,ha,_⟩ := uniformExample t
  apply le_of_tendsto (pair_limit H S j l ha)
  filter_upwards [S.estimate A ha j,S.estimate A ha l] with n hn hn'
  exact (pair_risk A n S j l).trans (add_le_add hn hn')

lemma summable_increments [IsProbabilityMeasure μ] (H : SamplingLaw μ M t) (S : Scheme t) :
    ∀ᵐ ω ∂μ, Summable (fun j => delta (S.approx j (M ω)) (S.approx (j+1) (M ω))) := by
  let F := fun (j : ℕ) (ω : Ω) => delta (S.approx j (M ω)) (S.approx (j+1) (M ω))
  have hm (j : ℕ) : Measurable (F j) := pair_meas H S _ _
  have hp (j : ℕ) : 0 ≤ᵐ[μ] F j := Eventually.of_forall fun _ => delta_nonneg _ _
  have hi (j : ℕ) : Integrable (F j) μ :=
    Integrable.of_bound (hm j).aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact delta_abs _ _)
  have hs : Summable (fun j => ∫ ω, F j ω ∂μ) := by
    have h : Summable (fun j => 5 * tol j + 5 * tol (j+1)) :=
      (tol_sum.mul_left 5).add (((summable_nat_add_iff 1).mpr tol_sum).mul_left 5)
    exact Summable.of_nonneg_of_le (fun j => integral_nonneg_of_ae (hp j))
      (fun j => pair_average H S _ _) h
  have hn (j : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (F j ω)) μ :=
    (hm j).ennreal_ofReal.aemeasurable
  have hsum : (∫⁻ ω, ∑' j, ENNReal.ofReal (F j ω) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hn]
    simp only [← ofReal_integral_eq_lintegral_ofReal (hi _) (hp _)]
    exact hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hn) hsum] with ω hω
  exact (ENNReal.summable_toReal hω.ne).congr fun j =>
    ENNReal.toReal_ofReal (delta_nonneg _ _)

lemma delta_cauchy {z : ℕ → MassSpace}
    (h : Summable (fun j => delta (z j) (z (j+1)))) : CauchySeq z := by
  apply cauchySeq_of_summable_dist
  apply h.congr_atTop
  filter_upwards [h.tendsto_atTop_zero.eventually_lt_const zero_lt_one] with j hj
  exact min_eq_right (((min_lt_iff.mp hj).resolve_left (lt_irrefl _)).le)

/-- Successive samples have summable expected truncated distances. See `lem:samplelimit`. -/
theorem sampleLimit [IsProbabilityMeasure μ] (H : SamplingLaw μ M t) (S : Scheme t) :
    letI := borel MassSpace
    ∃ Z : Ω → MassSpace, Measurable Z ∧
      ∀ᵐ ω ∂μ, Tendsto (fun j => S.approx j (M ω)) atTop (𝓝 (Z ω)) := by
  let := borel MassSpace
  let : BorelSpace MassSpace := ⟨rfl⟩
  refine measurable_limit_of_tendsto_metrizable_ae (f := fun j ω => S.approx j (M ω))
    (fun j => (measurable_sample M H.eval (S.pos j) (S.k j)).aemeasurable) ?_
  exact (summable_increments H S).mono fun ω hω =>
    cauchySeq_tendsto_of_complete (delta_cauchy hω)

end Forward
end Entrance
