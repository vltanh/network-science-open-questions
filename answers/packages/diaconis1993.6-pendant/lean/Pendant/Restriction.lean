module

public import Pendant.Schur
public import Pendant.Lift

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V] [DecidableEq V]

private lemma off_layer (x : V) (k : ℕ) (f : Finset V → ℝ) :
    (∑ B ∈ layer (remaining x) k, f (includeRemaining x B)) =
      ∑ A ∈ (layer V k).filter (fun A => x ∉ A), f A := by
  apply sum_nbij (includeRemaining x)
  · intro B hB
    rw [mem_filter,mem_layer,includeRemaining,card_map]
    exact ⟨mem_layer.mp hB,fun h => notMem_erase x univ (property_of_mem_map_subtype B h)⟩
  · exact (map_injective _).injOn
  · intro A hA
    obtain ⟨ha,hx⟩ := mem_filter.mp hA
    have hsub : ∀ i ∈ A, i ∈ remaining x := fun i hi =>
      mem_erase.mpr ⟨fun he => hx (he ▸ hi),mem_univ i⟩
    have he : includeRemaining x (A.subtype (· ∈ remaining x)) = A := subtype_map_of_mem hsub
    refine ⟨A.subtype (· ∈ remaining x),?_,he⟩
    rw [mem_coe,mem_layer,← card_map (Function.Embedding.subtype (· ∈ remaining x))]
    exact (congrArg card he).trans (mem_layer.mp ha)
  · exact fun _ _ => rfl

lemma on_layer (x : V) (k : ℕ) (f : Finset V → ℝ) :
    (∑ B ∈ layer (remaining x) k, f (insert x (includeRemaining x B))) =
      siteTotal (k+1) f x := by
  rw [off_layer x k (fun B => f (insert x B)),siteTotal]
  apply sum_nbij' (insert x) (fun A => A.erase x)
  · intro A hA
    obtain ⟨ha,hx⟩ := mem_filter.mp hA
    simp only [mem_filter,mem_layer,card_insert_of_notMem hx,mem_layer.mp ha,mem_insert_self,and_self]
  · intro A hA
    obtain ⟨ha,hx⟩ := mem_filter.mp hA
    simp [mem_layer,card_erase_of_mem hx,mem_layer.mp ha]
  · exact fun _ h => erase_insert (mem_filter.mp h).2
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  · exact fun _ _ => rfl

lemma layer_parts (x : V) (k : ℕ) (f : Finset V → ℝ) :
    (∑ A ∈ layer V (k+1), f A) = (∑ B ∈ layer (remaining x) (k+1), f (includeRemaining x B)) +
      ∑ B ∈ layer (remaining x) k, f (insert x (includeRemaining x B)) := by
  rw [off_layer,on_layer,siteTotal]
  exact (sum_filter_add_sum_filter_not (layer V (k+1)) (fun A => x ∈ A) f).symm.trans (add_comm _ _)

private lemma move_parts (x : V) (k : ℕ) (f : Finset V → ℝ) (i j : remaining x) :
    moveEnergy (k+1) f i j =
      moveEnergy (k+1) (fun B => f (includeRemaining x B)) i j +
        moveEnergy k (fun B => f (insert x (includeRemaining x B))) i j := by
  have hmem (u : remaining x) (B : Finset (remaining x)) : (u:V) ∈ includeRemaining x B ↔ u ∈ B :=
    mem_map' (Function.Embedding.subtype (· ∈ remaining x))
  have hmove (B : Finset (remaining x)) :
      includeRemaining x (insert j (B.erase i)) = insert (j:V) ((includeRemaining x B).erase i) := by
    rw [includeRemaining,includeRemaining,map_insert,map_erase]
    rfl
  simp only [moveEnergy,sum_filter]
  rw [layer_parts x]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun B _ => by simp only [hmem,hmove]
  · apply sum_congr rfl
    intro B _
    simp only [mem_insert,remaining_ne x i,remaining_ne x j,false_or,hmem,hmove,
      erase_insert_of_ne (remaining_ne x i).symm]
    rw [insert_comm x (j:V)]

/-- The walk and the exclusion energies after eliminating a site. See `lem:reduce`. -/
theorem reduction {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (x : V) (k : ℕ) (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i) :
    (∀ γ : ℝ, 0 ≤ γ → Controls vertexCounting (weightedVertex w) γ →
      Controls vertexCounting (weightedVertex (reducedRates w x)) γ) ∧
    ∀ f : Finset V → ℝ,
      weightedExclusion (reducedRates w x) (k+1) (fun A => f (includeRemaining x A)) +
      weightedExclusion (reducedRates w x) k (fun A => f (insert x (includeRemaining x A))) ≤
      weightedExclusion w (k+1) f := by
  refine ⟨reduced_walk w x hw hsym,?_⟩
  intro f
  apply le_trans _ (reduced_slice w x (k+1) f hw hsym)
  simp only [weightedExclusion,rateEnergy,move_parts x,mul_add,sum_add_distrib,add_div,le_refl]

end Pendant
