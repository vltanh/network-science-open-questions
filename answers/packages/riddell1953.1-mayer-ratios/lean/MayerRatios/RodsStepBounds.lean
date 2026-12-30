module

public import MayerRatios.RodsDefs

@[expose] public section

namespace MayerRatios.Rods.Grid

open Filter Finset MeasureTheory
open scoped Classical
noncomputable section

variable {m : ℕ} {w : ℕ → ℝ} {ι : Type} [Fintype ι]
variable {μ : Measure Axis} [IsFiniteMeasure μ] {a : Axis → ℕ}

lemma factor_range (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (i j : ℕ) : 0 ≤ factor m w i j ∧ factor m w i j ≤ 1 := by
  constructor
  · exact sum_nonneg fun k _ => by split <;> first | exact hw.pos k | exact le_rfl
  exact le_trans (sum_le_sum fun k _ => by split <;> first | exact le_rfl | exact hw.pos k) ht.le

lemma prefix_range (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (N : ℕ) (u : ι → ℕ) : 0 ≤ prefixWeight m w N u ∧ prefixWeight m w N u ≤ 1 := by
  unfold prefixWeight
  split
  · exact ⟨prod_nonneg fun _ _ => (factor_range hw ht _ _).1,
      prod_le_one₀ (fun _ _ => (factor_range hw ht _ _).1)
        fun _ _ => (factor_range hw ht _ _).2⟩
  exact ⟨le_rfl,zero_le_one⟩

lemma measurable_prefix (m : ℕ) (w : ℕ → ℝ) (ha : Measurable a) (N : ℕ) :
    Measurable (fun X : ι → Axis => prefixWeight m w N (a ∘ X)) := by
  have hx : Measurable (fun X : ι → Axis => a ∘ X) :=
    Measurable.of_eval fun i => ha.comp (measurable_pi_apply i)
  exact (measurable_of_countable (prefixWeight m w N)).comp hx

lemma prefix_integrable (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (ha : Measurable a) (N : ℕ) : Integrable (fun X : ι → Axis => prefixWeight m w N (a ∘ X))
      (Measure.pi (fun _ => μ)) := by
  refine (integrable_const (1:ℝ)).mono'
    (measurable_prefix m w ha N).aestronglyMeasurable (.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (prefix_range hw ht N _).1]
  exact (prefix_range hw ht N _).2

lemma discrete_range (hw : Concave.Weights (m+1) w) (ht : ∑ i ∈ range (m+1), w i = 1)
    (ha : Measurable a) (N r : ℕ) :
    0 ≤ discrete μ m w a N r ∧ discrete μ m w a N r ≤ μ.real Set.univ ^ r / r.factorial := by
  have hi := prefix_integrable (ι := Fin r) (μ := μ) hw ht ha N
  have h := integral_mono hi (integrable_const (1:ℝ))
    (fun X => (prefix_range hw ht N (a ∘ X)).2)
  rw [integral_const,smul_eq_mul,mul_one,Measure.real_def,Measure.pi_univ,
    ENNReal.toReal_prod,prod_const,card_univ,Fintype.card_fin] at h
  exact ⟨div_nonneg (integral_nonneg fun X => (prefix_range hw ht N (a ∘ X)).1)
    (by positivity),div_le_div_of_nonneg_right h (by positivity)⟩

end
end MayerRatios.Rods.Grid
