module

public import DimerLimit.Basic

public section

open Finset

namespace DimerLimit

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {S : Finset V} {b : Finset V → ℝ}
    {u v z : V} {e : Finset V}

/-- Starting at a vertex, grow a closed set without increasing the
number of vertices by more than the number of internal edges added. -/
theorem patch_exists (h : Pairs G) (v : V) :
    ∃ S : Finset V, v ∈ S ∧ Closed G S ∧ #S ≤ #(inside G S) + 1 := by
  let A := insert v (covered G)
  let F := A.powerset.filter fun S => v ∈ S ∧ #S ≤ #(inside G S) + 1
  have ok (D : Finset V) : D ∈ F ↔ D ⊆ A ∧ v ∈ D ∧ #D ≤ #(inside G D) + 1 := by
    simp only [F, mem_filter, mem_powerset]
  have init : {v} ∈ F := (ok _).mpr (by simp [A])
  obtain ⟨S,hs,maximal⟩ := exists_max_image F card ⟨_,init⟩
  obtain ⟨sub,hv,hc⟩ := (ok S).mp hs
  refine ⟨S,hv,?_,hc⟩
  intro e he x hx hxs
  by_contra no
  have inter : 1 ≤ #(S ∩ e) := card_pos.mpr ⟨x,mem_inter.mpr ⟨hxs,hx⟩⟩
  have grow : #(S ∪ e) ≤ #S + 1 := by
    have sum := card_union_add_card_inter S e
    rw [h e he] at sum
    omega
  have edges : inside G S ⊂ inside G (S ∪ e) := by
    constructor
    · intro f hf
      exact mem_inside.mpr ⟨(mem_inside.mp hf).1,(mem_inside.mp hf).2.trans subset_union_left⟩
    · intro le
      exact no (mem_inside.mp (le (mem_inside.mpr ⟨he,subset_union_right⟩))).2
  have sub' : e ⊆ A := by
    intro y hy
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨e,he,hy⟩)
  have hi := card_lt_card edges
  have yes := maximal (S ∪ e) ((ok _).mpr
    ⟨union_subset sub sub',mem_union_left _ hv,by omega⟩)
  exact no (subset_union_right.trans (eq_of_subset_of_card_le subset_union_left yes).symm.subset)

/-- A deterministic choice depending only on the union and the base point. -/
noncomputable def patch (G : Edges V) (v : V) : Finset V := by
  classical
  exact if g : Pairs G then (patch_exists g v).choose else {v}

theorem patch_spec (h : Pairs G) (v : V) :
    v ∈ patch G v ∧ Closed G (patch G v) ∧
      #(patch G v) ≤ #(inside G (patch G v)) + 1 := by
  unfold patch
  rw [dite_eq_left h]
  exact (patch_exists h v).choose_spec

theorem edges_union (g : Pairs M) (h : Pairs N) : Pairs (M ∪ N) := by
  intro e he
  exact (mem_union.mp he).elim (g e) (h e)

theorem escape (hM : Matching M) (hN : Matching N) (gM : Pairs M) (gN : Pairs N)
    (hu : free M u) (hz : free M z) (hv : free N v) (ne : u ≠ z) :
    u ∉ patch (M ∪ N) v ∨ z ∉ patch (M ∪ N) v := by
  let C := patch (M ∪ N) v
  obtain ⟨vc,_,grow⟩ := patch_spec (edges_union gM gN) v
  have c₁ := twice_inside hM gM C
  have c₂ := twice_inside hN gN C
  have d₁ : Disjoint (covered (inside M C)) {u,z} := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact hu _ (inside_subset he) xe
    exact hz _ (inside_subset he) xe
  have d₂ : Disjoint (covered (inside N C)) {v} := by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
    obtain rfl := mem_singleton.mp h
    exact hv _ (inside_subset he) xe
  by_contra! fail
  have k : {u,z} ⊆ C := by
    intro a ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact fail.1
    exact fail.2
  have d := card_le_card (union_subset covered_inside k :
    covered (inside M C) ∪ {u,z} ⊆ C)
  have d' := card_le_card (union_subset covered_inside (singleton_subset_iff.mpr vc) :
    covered (inside N C) ∪ {v} ⊆ C)
  rw [card_union_of_disjoint d₁,card_pair ne,c₁] at d
  rw [card_union_of_disjoint d₂,card_singleton,c₂] at d'
  have w : inside (M ∪ N) C = inside M C ∪ inside N C := filter_union _ _ _
  change #C ≤ #(inside (M ∪ N) C) + 1 at grow
  rw [w] at grow
  have j := card_union_le (inside M C) (inside N C)
  omega

end DimerLimit
