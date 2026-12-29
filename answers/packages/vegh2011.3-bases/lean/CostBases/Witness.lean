module

public import CostBases.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CostBases

variable {A V : Type}

private lemma forced (u : Vertex) (h : #(neighbors start {u}) = 1)
    (F : Graph) (ht : Connected 2 (start ∪ F)) : 1 ≤ degree F u := by
  by_contra bad
  have none (e) (he : e ∈ F) (k : e.1 = u ∨ e.2 = u) : False :=
    bad (card_pos.mpr ⟨e,mem_filter.mpr ⟨he,k⟩⟩)
  have sub : neighbors (start ∪ F) {u} ⊆ neighbors start {u} := by
    intro v hv
    obtain ⟨m,n,e,he,p⟩ := mem_filter.mp hv
    rcases mem_union.mp he with a|b
    · exact mem_filter.mpr ⟨m,n,e,a,p⟩
    exfalso
    apply none e b
    rcases p with p|p
    · exact Or.inl (mem_singleton.mp p.1)
    exact Or.inr (mem_singleton.mp p.1)
  have c := card_le_card sub
  have d := ht {u} (mem_powerset.mpr (subset_univ _)) (by simp)
  rw [card_singleton] at d
  omega

set_option maxHeartbeats 3000000 in
private lemma two (G : Graph) (h : G = start ∪ short ∨ G = start ∪ long) :
    Connected 2 G := by
  rcases h with rfl|rfl <;> unfold Connected <;> decide +kernel

/-- Positive edge costs allow optimum augmentations with different degree sums. See `thm:obstruction`. -/
theorem obstruction :
    Connected 1 start ∧ (∀ u v : Vertex, u ≠ v → 0 < weight u + weight v) ∧
    Fresh short ∧ Fresh long ∧ Connected 2 (start ∪ short) ∧ Connected 2 (start ∪ long) ∧
    cost short = 2 ∧ cost long = 2 ∧
    (∀ F : Graph, Connected 2 (start ∪ F) → 2 ≤ cost F) ∧
    (∑ v, degree short v) ≠ (∑ v, degree long v) := by
  refine ⟨?_,?_,?_,?_,two _ (Or.inl rfl),two _ (Or.inr rfl),?_,?_,?_,?_⟩
  · unfold Connected
    decide +kernel
  · decide +kernel
  · unfold Fresh
    decide +kernel
  · unfold Fresh
    decide +kernel
  · decide +kernel
  · decide +kernel
  · intro F ht
    have h := forced 0 (by decide +kernel) F ht
    have t := forced 4 (by decide +kernel) F ht
    let J : Finset Vertex := {0,4}
    have le : (∑ v ∈ J, weight v * degree F v) ≤ cost F :=
      Finset.sum_le_sum_of_subset (subset_univ _)
    have zw : weight 0 = 1 := by decide +kernel
    have fw : weight 4 = 1 := by decide +kernel
    have ne : (0 : Vertex) ≠ 4 := by decide
    simp [J,ne,zw,fw] at le
    omega
  decide +kernel

end CostBases
