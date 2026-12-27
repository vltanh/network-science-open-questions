module

public import DimerLimit.GapMass

@[expose] public section

open Finset

namespace DimerLimit.Gap

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ}
    {A B C : Finset V}

def Clears (A : Finset V) (M : Edges V) := ∀ x ∈ A, free M x

theorem patch_count (g : Pairs G) (m : M ∈ ensemble G) (n : N ∈ ensemble G)
    (a : Clears A M) (v : V) : #(A ∩ patch (M ∪ N) v) ≤ 2 := by
  let C := patch (M ∪ N) v
  obtain ⟨mg,mm⟩ := mem_ensemble.mp m
  obtain ⟨ng,nn⟩ := mem_ensemble.mp n
  have p := g.subset mg
  have q := g.subset ng
  have grow : #C ≤ #(inside (M ∪ N) C) + 1 := (patch_spec (edges_union p q) v).2.2
  have dis : Disjoint (covered (inside M C)) (A ∩ C) := by
    apply disjoint_left.mpr
    intro x hx ha
    obtain ⟨e,he,xe⟩ := mem_biUnion.mp hx
    exact a x (mem_inter.mp ha).1 e (inside_subset he) xe
  have r := card_le_card (union_subset covered_inside inter_subset_right :
    covered (inside M C) ∪ (A ∩ C) ⊆ C)
  have s := card_le_card (covered_inside : covered (inside N C) ⊆ C)
  rw [card_union_of_disjoint dis,twice_inside mm p] at r
  rw [twice_inside nn q] at s
  have w : inside (M ∪ N) C = inside M C ∪ inside N C := filter_union _ _ _
  rw [w] at grow
  have j := card_union_le (inside M C) (inside N C)
  change #(A ∩ C) ≤ 2
  omega

def Pick (A B : Finset V) (G : Edges V) := ∃ C, Closed G C ∧ A ∩ C = B

theorem mark_pair (g : Pairs G) (m : M ∈ ensemble G) (n : N ∈ ensemble G)
    (a : Clears A M) (large : 2 ≤ #A) :
    ∃ B ∈ A.powersetCard 2, Pick A B (M ∪ N) := by
  have pg := edges_union (g.subset (mem_ensemble.mp m).1) (g.subset (mem_ensemble.mp n).1)
  by_cases two : ∃ u, #(A ∩ patch (M ∪ N) u) = 2
  · obtain ⟨u,hu⟩ := two
    exact ⟨_,mem_powersetCard.mpr ⟨inter_subset_left,hu⟩,_,(patch_spec pg u).2.1,rfl⟩
  have single (u) (hu : u ∈ A) : A ∩ patch (M ∪ N) u = {u} := by
    symm
    apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu,(patch_spec pg u).1⟩))
    rw [card_singleton]
    have c := patch_count g m n a u
    have d : #(A ∩ patch (M ∪ N) u) ≠ 2 := fun h => two ⟨u,h⟩
    omega
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp large
  refine ⟨{u,v},mem_powersetCard.mpr ⟨?_,card_pair ne⟩,
    patch (M ∪ N) u ∪ patch (M ∪ N) v,?_,?_⟩
  · exact insert_subset hu (singleton_subset_iff.mpr hv)
  · intro e he x hx h
    rcases mem_union.mp h with t|t
    · exact ((patch_spec pg u).2.1 e he x hx t).trans subset_union_left
    exact ((patch_spec pg v).2.1 e he x hx t).trans subset_union_right
  · rw [inter_union_distrib_left,single u hu,single v hv]
    simp

noncomputable def chosen (A B : Finset V) (G : Edges V) : Finset V := by
  classical
  exact if h : Pick A B G then h.choose else ∅

noncomputable def markTurn (A B : Finset V) (p : Edges V × Edges V) :=
  let s := chosen A B (p.1 ∪ p.2)
  (exchange s p.1 p.2, exchange s p.2 p.1)

theorem mark_inv (A B : Finset V) : Function.Involutive (markTurn A B) := by
  intro p
  simp only [markTurn,exchange_union,exchange_twice]

theorem mark_transport (m : M ∈ ensemble G) (n : N ∈ ensemble G)
    (a : Clears A M) (hit : Pick A B (M ∪ N)) :
    markTurn A B (M,N) ∈ event G (Clears (A \ B)) ×ˢ event G (Clears B) := by
  let C := chosen A B (M ∪ N)
  obtain ⟨cl,eq⟩ : Closed (M ∪ N) C ∧ A ∩ C = B := by
    unfold C chosen
    rw [dite_eq_left hit]
    exact hit.choose_spec
  have cr : Closed (N ∪ M) C := by rw [union_comm]; exact cl
  refine mem_product.mpr ⟨mem_event.mpr ⟨mem_ensemble.mp (exchange_mem cl m n),?_⟩,
    mem_event.mpr ⟨mem_ensemble.mp (exchange_mem cr n m),?_⟩⟩
  · intro u hu e he ue
    obtain ⟨ua,ub⟩ := mem_sdiff.mp hu
    rcases mem_exchange.mp he with h|h
    · exact ub (eq ▸ mem_inter.mpr ⟨ua,h.2 ue⟩)
    exact a u ua e h.1 ue
  · intro u hu e he ue
    obtain ⟨ua,uc⟩ := mem_inter.mp (eq.symm ▸ hu : u ∈ A ∩ C)
    rcases mem_exchange.mp he with h|h
    · exact a u ua e h.1 ue
    exact h.2 (cr _ (mem_union_left _ h.1) u ue uc)

theorem free_sum (g : Pairs G) (hb : ∀ e ∈ G, 0 ≤ b e) (large : 2 ≤ #A) :
    prob G b (Clears A) ≤
      ∑ B ∈ A.powersetCard 2, prob G b (Clears (A \ B)) * prob G b (Clears B) := by
  classical
  rw [← left_mass hb]
  have p (z) (hz : z ∈ event G (Clears A) ×ˢ ensemble G) : 0 ≤ pair G b z :=
    pair_nonneg hb (from_event (mem_product.mp hz).1) (mem_product.mp hz).2
  apply le_trans (finite_budget (Q := fun B z => Pick A B (z.1 ∪ z.2)) (I := A.powersetCard 2) p ?_)
  · apply sum_le_sum
    intro B _
    rw [← rect]
    apply push_sum (markTurn A B)
    · intro z hz
      obtain ⟨sz,w⟩ := mem_filter.mp hz
      obtain ⟨m,n⟩ := mem_product.mp sz
      exact mark_transport (from_event m) n (mem_event.mp m).2 w
    · exact (mark_inv A B).injective.injOn
    · intro z _
      unfold pair wt markTurn
      simp only [div_mul_div_comm,exchange_mass]
      exact le_rfl
    · intro z hz
      obtain ⟨m,n⟩ := mem_product.mp hz
      exact pair_nonneg hb (from_event m) (from_event n)
  · intro z hz
    obtain ⟨m,n⟩ := mem_product.mp hz
    exact mark_pair g (from_event m) n (mem_event.mp m).2 large

end DimerLimit.Gap
