module

public import SparseColours.SurplusConnect

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Surplus

open Occ

variable {V : Type} [Fintype V] {x : Graph V} {S A B : Finset V} {u v w : V}

/-- The pieces cover S and meet in at most one vertex. No edge joins
the two parts outside their intersection. -/
structure Split (x : Graph V) (S A B : Finset V) : Prop where
  union : A ∪ B = S
  unique : ∀ u ∈ A, u ∈ B → ∀ v ∈ A, v ∈ B → u = v
  cross : ∀ u ∈ A, ∀ v ∈ B, Adj x u v → u ∈ B ∨ v ∈ A

lemma split_across (hA : A ⊆ S) (hc : ClosedPart x S A) : Split x S A (S \ A) where
  union := by
    ext u
    simp only [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun hu => hA hu) And.left,fun hu =>
      or_iff_not_imp_left.mpr fun hn => ⟨hu,hn⟩⟩
  unique := fun _ ha hb => ((mem_sdiff.mp hb).2 ha).elim
  cross := fun _ hu _ hv he => Or.inr (hc _ hu _ (mem_sdiff.mp hv).1 he)

lemma split_vertex (hv : v ∈ S) (hA : A ⊆ S.erase v) (hc : ClosedPart x (S.erase v) A) :
    Split x S (insert v A) (S \ A) where
  union := by
    ext u
    simp only [mem_union,mem_insert,mem_sdiff]
    have hh : u ∈ A → u ∈ S := fun hu => (mem_erase.mp (hA hu)).2
    grind
  unique := by
    intro u hu hu' w hw hw'
    exact ((mem_insert.mp hu).resolve_right (mem_sdiff.mp hu').2).trans
      ((mem_insert.mp hw).resolve_right (mem_sdiff.mp hw').2).symm
  cross := by
    intro u hu w hw he
    rcases mem_insert.mp hu with rfl|h
    · exact .inl (mem_sdiff.mpr ⟨hv,fun ha => (mem_erase.mp (hA ha)).1 rfl⟩)
    by_cases hwv : w = v
    · exact .inr (mem_insert.mpr (.inl hwv))
    exact .inr (mem_insert.mpr (.inr (hc u h w
      (mem_erase.mpr ⟨hwv,(mem_sdiff.mp hw).1⟩) he)))

lemma Split.left (h : Split x S A B) : A ⊆ S := by rw [← h.union]; exact subset_union_left
lemma Split.right (h : Split x S A B) : B ⊆ S := by rw [← h.union]; exact subset_union_right

lemma Split.cover (h : Split x S A B) (hu : u ∈ S) (hv : v ∈ S) (he : Adj x u v) :
    (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
  rw [← h.union,mem_union] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact .inl ⟨hu,hv⟩
  · exact (h.cross _ hu _ hv he).elim (fun hb => .inr ⟨hb,hv⟩) (fun ha => .inl ⟨hu,ha⟩)
  · exact (h.cross _ hv _ hu he.symm).elim (fun hb => .inr ⟨hu,hb⟩) (fun ha => .inl ⟨ha,hv⟩)
  · exact .inr ⟨hu,hv⟩

lemma Split.edges (h : Split x S A B) :
    insideSet S x = insideSet A x + insideSet B x := by
  rw [← Multiset.filter_add_not (fun e : Pair V => e.val.1 ∈ A ∧ e.val.2 ∈ A)
    (insideSet S x)]
  simp only [insideSet,Multiset.filter_filter]
  refine congrArg₂ (· + ·) (Multiset.filter_congr fun e _ => ?_)
    (Multiset.filter_congr fun e he => ?_)
  · exact ⟨And.left,fun ha => ⟨ha,h.left ha.1,h.left ha.2⟩⟩
  exact ⟨fun hh => (h.cover hh.2.1 hh.2.2 (adj_of_mem he)).resolve_left hh.1,
    fun hb => ⟨fun ha => ends e (h.unique _ ha.1 hb.1 _ ha.2 hb.2),h.right hb.1,h.right hb.2⟩⟩

lemma cut_pieces (hc : Connected x S) (hv : v ∈ S) (h : ¬ Connected x (S.erase v)) :
    ∃ A ⊂ S, ∃ B ⊂ S, Connected x A ∧ Connected x B ∧ Split x S A B ∧
      A.card + B.card = S.card + 1 := by
  obtain ⟨U,hU,hne,hcl⟩ := cut_of_disconnected h
  have hsub := hU.1.trans (erase_subset v S)
  have hvU : v ∉ U := fun h => (mem_erase.mp (hU.1 h)).1 rfl
  have hv' : S \ U = insert v ((S.erase v) \ U) := by
    ext u
    simp only [mem_sdiff,mem_insert,mem_erase]
    grind
  have hab : insert v U ⊂ S := by
    refine ⟨insert_subset hv hsub,fun hsub' => hU.2 ?_⟩
    intro u hu
    exact (mem_insert.mp (hsub' (mem_erase.mp hu).2)).resolve_left (mem_erase.mp hu).1
  have hb : S \ U ⊂ S := by
    obtain ⟨u,hu⟩ := hne
    exact ⟨sdiff_subset,fun h' => (mem_sdiff.mp (h' (hsub hu))).2 hu⟩
  refine ⟨_,hab,_,hb,connected_piece hc hv hU.1 hcl,?_,split_vertex hv hU.1 hcl,?_⟩
  · rw [hv']
    exact connected_piece hc hv sdiff_subset (closed_complement hcl)
  rw [card_insert_of_notMem hvU,card_sdiff_of_subset hsub]
  have := card_le_card hsub
  omega

variable (q : ℕ) [NeZero q]

omit [NeZero q] in
lemma cost_agree (x : Graph V) {c d : V → Fin q} (h : ∀ u ∈ S, c u = d u) :
    cost q (insideSet S x) c = cost q (insideSet S x) d := by
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl fun e he => ?_
  have hs : e.val.1 ∈ S ∧ e.val.2 ∈ S := (Multiset.mem_filter.mp he).2
  rw [h _ hs.1,h _ hs.2]

omit [NeZero q] in
lemma cost_translate (x : Graph V) (c : V → Fin q) (j : Fin q) :
    cost q x (fun v => c v + j) = cost q x c := by
  simp only [cost,add_right_cancel_iff]

lemma Split.paste (h : Split x S A B) (c d : V → Fin q) :
    ∃ g : V → Fin q, cost q (insideSet A x) g = cost q (insideSet A x) c ∧
      cost q (insideSet B x) g = cost q (insideSet B x) d := by
  have hj : ∃ j : Fin q, ∀ u ∈ A, u ∈ B → c u = d u + j := by
    by_cases hi : (A ∩ B).Nonempty
    · obtain ⟨v,hv⟩ := hi
      obtain ⟨ha,hb⟩ := mem_inter.mp hv
      refine ⟨c v - d v,fun u hu hu' => ?_⟩
      rw [h.unique u hu hu' v ha hb,← sub_eq_iff_eq_add']
    exact ⟨0,fun u hu hu' => (hi ⟨u,mem_inter.mpr ⟨hu,hu'⟩⟩).elim⟩
  obtain ⟨j,hj⟩ := hj
  refine ⟨fun u => if u ∈ A then c u else d u + j,
    cost_agree q x (fun _ hu => ite_eq_left hu),?_⟩
  refine (cost_agree q x (d:=fun u => d u+j) ?_).trans (cost_translate q _ d j)
  intro u hu
  split
  · exact hj _ (by assumption) hu
  · rfl

lemma Split.costs (h : Split x S A B) :
    opt q (insideSet S x) = opt q (insideSet A x) + opt q (insideSet B x) := by
  apply le_antisymm
  · obtain ⟨c,hc⟩ := exists_opt q (insideSet A x)
    obtain ⟨d,hd⟩ := exists_opt q (insideSet B x)
    obtain ⟨g,hg,hg'⟩ := h.paste q c d
    refine (opt_le q (insideSet S x) g).trans_eq ?_
    rw [h.edges,cost_plus,hg,hg',hc,hd]
  obtain ⟨c,hc⟩ := exists_opt q (insideSet S x)
  rw [← hc,h.edges,cost_plus]
  exact Nat.add_le_add (opt_le _ _ _) (opt_le _ _ _)

end SparseColours.Surplus
