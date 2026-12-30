module

public import MayerRatios.GhostDefs
public import MayerRatios.NbcBernoulli

@[expose] public section

namespace MayerRatios.Ghost

open Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] {d : ℕ} {f g : Space d → ℝ}

/-- Each ordered pair survives independently with its optional factor as probability. -/
private def chance (t : Tree ι) (f g : Space d → ℝ) (E : Finset (ι × ι))
    (z : ι → Tree.Draw d) : ℝ :=
  Nbc.probability (fun e => Profile.choice t f g z e.1 e.2) univ Eᶜ

private lemma chance_nonneg (t : Tree ι) (hf : Repulsive f) (hg : Gate g)
    (E : Finset (ι × ι)) (z : ι → Tree.Draw d) : 0 ≤ chance t f g E z :=
  Nbc.probability_nonneg (w := fun e : ι × ι => Profile.choice t f g z e.1 e.2)
    (fun e => (Profile.choice_range t hf hg z e.1 e.2).1)
    (fun e => (Profile.choice_range t hf hg z e.1 e.2).2) _ _

private lemma expand (t : Tree ι) (f g : Space d → ℝ) (S : Finset ι) (z : ι → Tree.Draw d) :
    (∏ i ∈ S, ∏ j ∈ S, Profile.choice t f g z i j) =
      ∑ E, chance t f g E z * (if clean E S then 1 else 0) := by
  let w := fun e : ι × ι => Profile.choice t f g z e.1 e.2
  have h := Nbc.marginal w (subset_univ (S ×ˢ S))
  rw [prod_product,powerset_univ] at h
  refine h.trans ?_
  refine sum_bij' (fun H _ => Hᶜ) (fun E _ => Eᶜ)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun _ _ => compl_compl _) (fun _ _ => compl_compl _) ?_
  intro H _
  have hc : clean Hᶜ S ↔ S ×ˢ S ⊆ H := by
    constructor
    · intro h e he
      obtain ⟨hi,hj⟩ := mem_product.mp he
      exact not_not.mp fun a => h _ hi _ hj (mem_compl.mpr a)
    · intro h i hi j hj he
      exact mem_compl.mp he (h (mem_product.mpr ⟨hi,hj⟩))
  simp [hc,chance,w]

private lemma chance_int (t : Tree ι) (hf : Repulsive f) (hg : Gate g) (E : Finset (ι × ι)) :
    Integrable (chance t f g E) (Tree.sample ι f) := by
  have := Tree.sample_prob ι hf
  have hm : Measurable (chance t f g E) := by
    unfold chance Nbc.probability
    exact (Finset.measurable_prod _ (fun e _ => Profile.choice_meas t hf hg e.1 e.2)).mul
      (Finset.measurable_prod _ fun e _ => measurable_const.sub (Profile.choice_meas t hf hg e.1 e.2))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (chance_nonneg t hf hg E z)]
  have h : (1 : ℝ) = ∑ H, chance t f g H z := by simpa [clean] using expand t f g ∅ z
  rw [h]
  exact single_le_sum (fun H _ => chance_nonneg t hf hg H z) (mem_univ E)

/-- Integrating over displacements, priorities and the independent conflict indicators. -/
theorem pattern {ι : Type} [Fintype ι] {d : ℕ} {f g : Space d → ℝ} (hf : Repulsive f) (hg : Gate g)
    (t : Tree ι) :
    ∃ p : Finset (ι × ι) → ℝ, (∀ E, 0 ≤ p E) ∧
      ∀ n, face t f g n = ∑ E, p E * Ghost.count t E n := by
  refine ⟨fun E => ∫ z, chance t f g E z ∂Tree.sample ι f,
    fun E => integral_nonneg (chance_nonneg t hf hg E), fun n => ?_⟩
  unfold face Ghost.count
  simp_rw [mul_sum]
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun S _ => ?_
  simp_rw [expand]
  rw [integral_finsetSum _ (fun E _ => (chance_int t hf hg E).mul_const
    (if clean E S then (1:ℝ) else 0))]
  exact sum_congr rfl fun E _ => integral_mul_const _ _

end
end MayerRatios.Ghost
