module

public import MatchingRatio.Tile

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

theorem combine_tiles (d : Disjoint S T) (m : M ∈ tiles G S) (n : N ∈ tiles G T) :
    M ∪ N ∈ tiles G (S ∪ T) := by
  refine mem_tiles.mpr ⟨mem_ensemble.mpr ⟨union_subset (tile_sub m) (tile_sub n),?_⟩,?_⟩
  · intro e he f hf x xe xf
    rcases mem_union.mp he with a|a <;> rcases mem_union.mp hf with k|k
    · exact tile_mat m _ a _ k x xe xf
    · exact (disjoint_left.mp d (in_cover m a xe) (in_cover n k xf)).elim
    · exact (disjoint_left.mp d (in_cover m k xf) (in_cover n a xe)).elim
    exact tile_mat n _ a _ k x xe xf
  rw [covered,union_biUnion,← covered,← covered,(mem_tiles.mp m).2,(mem_tiles.mp n).2]

theorem part_eq (g : Pairs G) (d : Disjoint S T) (m : M ∈ tiles G S) (n : N ∈ tiles G T) :
    inside (M ∪ N) S = M := by
  ext e
  rw [mem_inside,mem_union]
  constructor
  · rintro ⟨h|h,sub⟩
    · exact h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #e by rw [g _ (tile_sub n h)]; decide)
    exact (disjoint_left.mp d (sub hx) (in_cover n h hx)).elim
  intro em
  exact ⟨.inl em,in_cover m em⟩

def Apart (G : Edges V) (S T : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, ({x,y} : Finset V) ∉ G

theorem Apart.symm (d : Apart G S T) : Apart G T S := by
  intro x hx y hy
  rw [pair_comm]
  exact d _ hy _ hx

theorem Apart.restrict (g : Pairs G) (d : Apart G S T) (m : M ∈ tiles G (S ∪ T)) :
    inside M S ∈ tiles G S := by
  have q := tile_mat m
  refine mem_tiles'.mpr ⟨mem_ensemble.mpr ⟨inside_subset.trans (tile_sub m),
    q.subset inside_subset⟩,?_⟩
  intro x
  constructor
  · intro f xs
    have c := (tile_free m x).not.mpr (not_not.mpr (mem_union_left T xs))
    unfold free at c
    push Not at c
    obtain ⟨e,he,xe⟩ := c
    apply f e (mem_inside.mpr ⟨he,?_⟩) xe
    intro y ye
    rcases mem_union.mp (in_cover m he ye) with a|a
    · exact a
    by_cases eq : x = y
    · exact eq ▸ xs
    exact (d _ xs _ a (by rw [Pairs.eq g (tile_sub m he) eq xe ye]; exact tile_sub m he)).elim
  exact fun ns e h xe => ns ((mem_inside.mp h).2 xe)

theorem Apart.count_mul (d : Apart G S T) (g : Pairs G) (dis : Disjoint S T) :
    count G (S ∪ T) = count G S * count G T := by
  unfold count
  rw [← card_product]
  symm
  apply card_bij fun p _ => p.1 ∪ p.2
  · exact fun _ m => combine_tiles dis (mem_product.mp m).1 (mem_product.mp m).2
  · intro p hp q hq eq
    obtain ⟨pm,pn⟩ := mem_product.mp hp
    obtain ⟨qm,qn⟩ := mem_product.mp hq
    apply Prod.ext
    · rw [← part_eq g dis pm pn,eq,part_eq g dis qm qn]
    rw [← part_eq g dis.symm pn pm,union_comm,eq,union_comm,part_eq g dis.symm qn qm]
  intro M m
  have a := d.restrict g m
  have b' := d.symm.restrict g (show M ∈ tiles G (T ∪ S) by rwa [union_comm])
  refine ⟨(inside M S,inside M T),mem_product.mpr ⟨a,b'⟩,?_⟩
  change inside M S ∪ inside M T = M
  apply eq_of_subset_of_card_le (union_subset inside_subset inside_subset)
  have := tile_count g (combine_tiles dis a b')
  have := tile_count g m
  omega

end MatchingRatio
