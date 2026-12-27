module

public import MatchingRatio.Cluster

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

omit [Fintype V] in
theorem Closed.diff (a : Closed G S) (d : Closed G D) : Closed G (S \ D) := by
  intro e he x xe hx y ye
  obtain ⟨xs,xd⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨a e he x xe xs ye,fun yd => xd (d e he y ye yd xe)⟩

theorem reverse_cluster (h : y ∈ cluster G x) : x ∈ cluster G y := by
  have a := (full_closed G).diff (cluster_closed G y)
  by_contra no
  exact (mem_sdiff.mp (cluster_sub a (mem_sdiff.mpr ⟨mem_univ x,no⟩) h)).2
    (cluster_center _ _)

omit [Fintype V] in
theorem split_inside (g : Pairs M) (cl : Closed M S) (sub : S ⊆ D) :
    #(inside M S) + #(inside M (D \ S)) = #(inside M D) := by
  have dis : Disjoint (inside M S) (inside M (D \ S)) := by
    refine disjoint_left.mpr ?_
    intro e j k
    have v := g e (inside_subset j)
    obtain ⟨x,xe⟩ := card_pos.mp (show 0 < #e by omega)
    exact (mem_sdiff.mp ((mem_inside.mp k).2 xe)).2 ((mem_inside.mp j).2 xe)
  rw [← card_union_of_disjoint dis]
  congr 1
  ext e
  simp only [mem_union,mem_inside]
  constructor
  · rintro (h|h)
    · exact ⟨h.1,h.2.trans sub⟩
    exact ⟨h.1,h.2.trans sdiff_subset⟩
  · rintro ⟨em,ed⟩
    by_cases es : e ⊆ S
    · exact .inl ⟨em,es⟩
    exact .inr ⟨em,fun x xe => mem_sdiff.mpr ⟨ed xe,fun xs => es (cl _ em x xe xs)⟩⟩

theorem find_surplus (g : Pairs M) (h : Pairs N) (c : Closed (M ∪ N) H)
    (s : #(inside N H) < #(inside M H)) :
    ∃ x ∈ H, #(inside N (cluster (M ∪ N) x)) < #(inside M (cluster (M ∪ N) x)) := by
  classical
  let F := H.powerset.filter fun S => Closed (M ∪ N) S ∧ #(inside N S) < #(inside M S)
  have e : H ∈ F := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,c,s⟩
  obtain ⟨D,hd,mn⟩ := exists_min_image F card ⟨_,e⟩
  obtain ⟨dh,cl,pos⟩ := mem_filter.mp hd
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt pos)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #i by rw [g _ (inside_subset hi)]; decide)
  have xd : x ∈ D := (mem_inside.mp hi).2 hx
  refine ⟨x,mem_powerset.mp dh xd,?_⟩
  let B := cluster (M ∪ N) x
  have sub : B ⊆ D := cluster_sub cl xd
  have cB := cluster_closed (M ∪ N) x
  have i₁ := split_inside g (cB.mono subset_union_left) sub
  have i₂ := split_inside h (cB.mono subset_union_right) sub
  by_contra! no
  have sm : D \ B ∈ F := mem_filter.mpr ⟨mem_powerset.mpr
    (sdiff_subset.trans (mem_powerset.mp dh)),cl.diff cB,by
      unfold B at *
      omega⟩
  have j : D \ B ⊂ D := ⟨sdiff_subset,fun a =>
    (mem_sdiff.mp (a xd)).2 (cluster_center _ _)⟩
  exact (not_lt_of_ge (mn _ sm)) (card_lt_card j)

end MatchingRatio
