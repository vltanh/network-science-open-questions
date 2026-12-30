module

public import MayerRatios.Positive
public import Mathlib.Data.Fintype.Perm

@[expose] public section

namespace MayerRatios

open Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Sites

variable {n : ℕ} {D : Set (Space 3)} {U : Fin n → Set (Space 3)}

def placement (U : Fin n → Set (Space 3)) (σ : Equiv.Perm (Fin n)) (x : Fin n → Space 3) :=
  ∏ i, (U (σ i)).indicator (fun _ => (1:ℝ)) (x i)

lemma placement_mem {σ : Equiv.Perm (Fin n)} {x : Fin n → Space 3}
    (h : placement U σ x ≠ 0) (i : Fin n) : x i ∈ U (σ i) := by
  by_contra hi
  exact h (prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _))

lemma product_volume (hU : ∀ i, MeasurableSet (U i)) (σ : Equiv.Perm (Fin n)) :
    (∫ x, placement U σ x) = ∏ i, volume.real (U i) := by
  unfold placement
  erw [integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure (Space 3)))
    (fun i => (U (σ i)).indicator (fun _ => (1:ℝ)))]
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp [integral_indicator (hU (σ i))]

lemma unit_weight (hs : ∀ i, U i ⊆ D)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, 1 ≤ ∑ l, (x l - y l)^2)
    {σ : Equiv.Perm (Fin n)} {x : Fin n → Space 3} (h : ∀ i, x i ∈ U (σ i)) :
    Canon.gas hardCore D x = 1 := by
  rw [Canon.gas,Region.covers (fun i => hs _ (h i)),one_mul,Canon.boltzmann_product]
  refine prod_eq_one fun e he => ?_
  induction e using Sym2.ind with
  | _ i j =>
    simp only [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,SimpleGraph.top_adj] at he
    have hh := hsep _ _ (σ.injective.ne he) _ (h i) _ (h j)
    simp only [Canon.pair_eq sphereRepulsive,hardCore,Pi.sub_apply,
      ite_eq_right (not_lt.mpr hh),neg_zero,add_zero]

/-- A tuple with nonzero placement weight determines the assignment uniquely. -/
lemma disjoint_sum (hs : ∀ i, U i ⊆ D)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, 1 ≤ ∑ l, (x l - y l)^2)
    (x : Fin n → Space 3) :
    (∑ σ : Equiv.Perm (Fin n), placement U σ x) ≤ Canon.gas hardCore D x := by
  by_cases h : ∀ σ, placement U σ x = 0
  · rw [sum_eq_zero (fun σ _ => h σ)]
    exact mul_nonneg (Canon.inside_nonneg _ _) (Canon.boltzmann_range sphereRepulsive x).1
  obtain ⟨σ,hσ⟩ := not_forall.mp h
  have hm := placement_mem hσ
  rw [sum_eq_single_of_mem σ (mem_univ _)]
  · rw [unit_weight hs hsep hm]
    exact le_of_eq (prod_eq_one fun i _ => Set.indicator_of_mem (hm i) _)
  intro τ _ hne
  by_contra hτ
  apply hne
  apply Equiv.ext
  intro i
  by_contra hi
  have hh := hsep _ _ hi _ (placement_mem hτ i) _ (hm i)
  norm_num at hh

end Sites

open Sites

/-- Independent displacements within mutually separated site regions, including
all assignments of labels. -/
theorem siteVolume {n : ℕ} {D : Set (Space 3)} (hD : MeasurableSet D)
    (hV : volume D ≠ ⊤) (U : Fin n → Set (Space 3))
    (hU : ∀ i, MeasurableSet (U i)) (hs : ∀ i, U i ⊆ D)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ U i, ∀ y ∈ U j, 1 ≤ ∑ l, (x l - y l)^2) :
    (∏ i, volume.real (U i)) ≤ gasCoeff hardCore D n := by
  have hi (σ : Equiv.Perm (Fin n)) (_ : σ ∈ univ) : Integrable (placement U σ) volume := by
    refine Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure (Space 3)))
      (f := fun i => (U (σ i)).indicator (fun _ => (1:ℝ))) fun i => ?_
    exact (integrable_indicator_iff (hU (σ i))).mpr
      (integrableOn_const (measure_ne_top_of_subset (hs _) hV))
  have h := integral_mono (integrable_finsetSum _ hi) (Canon.gas_int (Fin n) sphereRepulsive hD hV)
    (disjoint_sum hs hsep)
  rw [integral_finsetSum _ hi,Canon.gas_norm _ sphereRepulsive D,Fintype.card_fin,
    sum_congr rfl (fun σ _ => product_volume hU σ),sum_const,nsmul_eq_mul,card_univ,
    Fintype.card_perm,Fintype.card_fin] at h
  exact le_of_mul_le_mul_left h (by positivity)

end
end MayerRatios
