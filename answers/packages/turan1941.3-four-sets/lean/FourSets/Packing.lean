module

public import FourSets.Basic

@[expose] public section

namespace FourSets

open Finset
variable {V W X T A B C D F S U : Pts} {E G H M R L : Fam} {x y z t b m k p : ℕ}

namespace Dual

/-- A partition into intersecting pairs of distinct edges. -/
inductive Pairs : Fam → ℕ → Prop
  | empty : Pairs ∅ 0
  | cons {E : Fam} {A B : Pts} {p : ℕ} (adj : Meets A B) (ne : A ≠ B) (a : A ∉ E) (b : B ∉ E)
      (h : Pairs E p) : Pairs (insert A (insert B E)) (p+1)

def Maximum (E : Fam) (p : ℕ) : Prop :=
  ∀ M ⊆ E, ∀ k, Pairs M k → k ≤ p

def Sparse (V : Pts) (E : Fam) : Prop :=
  ∀ x ∈ V, #(star E x) ≤ 2

def support (G : Fam) := G.biUnion id

@[simp] theorem in_support : x ∈ support G ↔ ∃ a ∈ G, x ∈ a := mem_biUnion

theorem Pairs.number (h : Pairs M p) : #M = 2 * p := by
  induction h with
  | empty => simp
  | cons adj he ha hb _ ih =>
    rw [card_insert_of_notMem (by simp [he,ha]),card_insert_of_notMem hb]
    omega

theorem Pairs.cover (h : Pairs M p) : ∃ T, Covers T M ∧ #T ≤ p := by
  induction h with
  | empty => exact ⟨∅,by simp [Covers]⟩
  | cons adj he ha hb _ ih =>
    obtain ⟨T,ht,hn⟩ := ih
    obtain ⟨x,hx,hx'⟩ := adj
    refine ⟨insert x T,?_,(card_insert_le ..).trans (Nat.add_le_add_right hn 1)⟩
    intro f hf
    simp only [mem_insert] at hf
    rcases hf with rfl|rfl|h
    · exact ⟨x,mem_insert_self ..,hx⟩
    · exact ⟨x,mem_insert_self ..,hx'⟩
    · exact (ht _ h).mono (subset_insert ..)

theorem single_cover (hu : Uniform V G) : ∃ T, Covers T G ∧ #T ≤ #G := by
  induction G using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Covers]⟩
  | @insert A G h ih =>
    obtain ⟨T,ht,hn⟩ := ih (fun _ he => hu _ (mem_insert_of_mem he))
    obtain ⟨x,hx⟩ := card_pos.mp
      (show 0 < #A by rw [(hu _ (mem_insert_self ..)).2]; decide)
    rw [card_insert_of_notMem h]
    refine ⟨insert x T,?_,(card_insert_le ..).trans (Nat.add_le_add_right hn 1)⟩
    intro f hf
    rcases mem_insert.mp hf with rfl|h
    · exact ⟨x,mem_insert_self ..,hx⟩
    · exact (ht _ h).mono (subset_insert ..)

theorem packing (E : Fam) :
    ∃ M G p, Pairs M p ∧ Disjoint M G ∧ M ∪ G = E ∧ Maximum E p := by
  classical
  let F := E.powerset.filter (fun A => ∃ k, Pairs A k)
  have h : ∅ ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),0,Pairs.empty⟩
  obtain ⟨M,hm,hm'⟩ := exists_max_image F card ⟨_,h⟩
  obtain ⟨hs,p,hp⟩ := mem_filter.mp hm
  refine ⟨M,E \ M,p,hp,sdiff_disjoint.symm,
    union_sdiff_of_subset (mem_powerset.mp hs),?_⟩
  intro A ha k hk
  have := hm' A (mem_filter.mpr ⟨mem_powerset.mpr ha,k,hk⟩)
  rw [hp.number,hk.number] at this
  omega

theorem free_disjoint (h : Pairs M p) (hd : Disjoint M G) (hm : Maximum (M ∪ G) p) :
    (↑G : Set Pts).PairwiseDisjoint id := by
  intro A ha B hb he
  by_contra hn
  have hpair := Pairs.cons (show Meets A B from not_disjoint_iff.mp hn) he
    (disjoint_right.mp hd ha) (disjoint_right.mp hd hb) h
  have := hm _ (by simp only [insert_subset_iff]; exact
    ⟨mem_union_right _ ha,mem_union_right _ hb,subset_union_left⟩) _ hpair
  omega

theorem free_count (hu : Uniform V (M ∪ G)) (h : Pairs M p)
    (hd : Disjoint M G) (hm : Maximum (M ∪ G) p) : #(support G) = 4 * #G := by
  rw [support,card_biUnion (free_disjoint h hd hm)]
  refine Eq.trans (sum_congr rfl (g := fun _ => 4) ?_) (by simp [Nat.mul_comm])
  intro f hf
  exact (hu _ (mem_union_right _ hf)).2

/-- An intersection cannot extend to a path between different unmatched edges. -/
theorem no_path (h : Pairs M p) (hd : Disjoint M G) (ne : A ≠ B)
    (ha : A ∉ M ∪ G) (hb : B ∉ M ∪ G)
    (hm : Maximum (insert A (insert B M) ∪ G) (p+1))
    (hx : X ∈ G) (hy : T ∈ G) (h₁ : Meets A X) (h₂ : Meets B T) : X = T := by
  by_contra he
  have hB := Pairs.cons h₂ (by grind) (by grind) (disjoint_right.mp hd hy) h
  have hX := disjoint_right.mp hd hx
  have hA := Pairs.cons h₁ (by grind) (by grind) (by grind) hB
  have := hm _ (by grind) _ hA
  omega

theorem rest_max (h : Maximum (insert A (insert B M) ∪ G) (p+1))
    (adj : Meets A B) (ne : A ≠ B) (ha : A ∉ M ∪ G) (hb : B ∉ M ∪ G) :
    Maximum (M ∪ G) p := by
  intro R hr t ht
  have h' := Pairs.cons adj ne (fun h' => ha (hr h')) (fun h' => hb (hr h')) ht
  have := h _ (by grind) _ h'
  omega

theorem Sparse.sep (hu : Uniform V E) (hd : Sparse V E) (ha : A ∈ E) (hb : B ∈ E)
    (hc : C ∈ E) (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) :
    Disjoint (A ∩ B) C := by
  refine disjoint_left.mpr fun x hx hz => ?_
  obtain ⟨hx,hy⟩ := mem_inter.mp hx
  have hs : ({A,B,C} : Fam) ⊆ star E x :=
    insert_subset_iff.mpr ⟨mem_star.mpr ⟨ha,hx⟩,insert_subset_iff.mpr
      ⟨mem_star.mpr ⟨hb,hy⟩,singleton_subset_iff.mpr (mem_star.mpr ⟨hc,hz⟩)⟩⟩
  have := (card_le_card hs).trans (hd _ ((hu A ha).1 hx))
  simp [hab,hac,hbc] at this

end Dual
end FourSets
