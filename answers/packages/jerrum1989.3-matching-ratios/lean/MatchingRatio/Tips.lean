module

public import MatchingRatio.Amplify

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

theorem count_mul_le (g : Pairs G) (d : Disjoint S T) :
    count G S * count G T ≤ count G (S ∪ T) := by
  unfold count
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => p.1 ∪ p.2)
  · exact fun _ m => combine_tiles d (mem_product.mp m).1 (mem_product.mp m).2
  intro p hp q hq eq
  obtain ⟨pm,pn⟩ := mem_product.mp hp
  obtain ⟨qm,qn⟩ := mem_product.mp hq
  dsimp only at eq
  apply Prod.ext
  · rw [← part_eq g d pm pn,eq,part_eq g d qm qn]
  rw [← part_eq g d.symm pn pm,union_comm,eq,union_comm,part_eq g d.symm qn qm]

theorem count_neighbors (xs : x ∈ S) (sub : T ⊆ S)
    (e : ∀ t ∈ T, ({x,t} : Finset V) ∈ G) :
    ∑ t ∈ T, count G (S \ {x,t}) ≤ count G S := by
  let F (t) := (tiles G S).filter fun M => ({x,t} : Finset V) ∈ M
  have dis : (T : Set V).PairwiseDisjoint F := by
    intro t _ s _ ne
    apply disjoint_left.mpr
    intro M h k
    obtain ⟨m,mt⟩ := mem_filter.mp h
    have eq := tile_mat m _ mt _ (mem_filter.mp k).2 x (by simp) (by simp)
    have a : t ∈ ({x,s} : Finset V) := eq ▸ (show t ∈ ({x,t} : Finset V) by simp)
    have b' : s ∈ ({x,t} : Finset V) := eq.symm ▸ (show s ∈ ({x,s} : Finset V) by simp)
    simp at a b'
    grind
  calc
    _ = ∑ t ∈ T, #(F t) := sum_congr rfl (fun t h => (count_using (e _ h) xs (sub h)).symm)
    _ = #(T.biUnion F) := (card_biUnion dis).symm
    _ ≤ count G S := card_le_card (biUnion_subset.mpr (fun _ _ => filter_subset _ _))

noncomputable def tips (G : Edges V) (S H : Finset V) := ∑ x ∈ H, count G (S.erase x)

theorem one_side (g : Pairs G) (dis : Disjoint S T)
    (xs : x ∉ S) (xt : x ∉ T) (sa : A ⊆ S) (tb : B ⊆ T)
    (adj : ∀ v ∈ B, ({x,v} : Finset V) ∈ G) :
    tips G S A * tips G T B ≤ tips G (insert x (S ∪ T)) A := by
  unfold tips
  rw [sum_mul]
  refine sum_le_sum ?_
  intro u hu
  have us := sa hu
  have ut := disjoint_left.mp dis us
  have ux : u ≠ x := fun eq => xs (eq ▸ us)
  have sub : B ⊆ (insert x (S ∪ T)).erase u := by
    intro v hv
    have vt := tb hv
    exact mem_erase.mpr ⟨fun eq => ut (eq ▸ vt),
      mem_insert_of_mem (mem_union_right _ vt)⟩
  have xmem : x ∈ (insert x (S ∪ T)).erase u :=
    mem_erase.mpr ⟨ux.symm,mem_insert_self _ _⟩
  apply le_trans _ (count_neighbors xmem sub adj)
  rw [mul_sum]
  refine sum_le_sum ?_
  intro v hv
  have vs := disjoint_right.mp dis (tb hv)
  have eq : (insert x (S ∪ T)).erase u \ {x,v} = S.erase u ∪ T.erase v := by
    ext
    simp
    grind
  rw [eq]
  exact count_mul_le g (dis.mono (erase_subset _ _) (erase_subset _ _))

end MatchingRatio
