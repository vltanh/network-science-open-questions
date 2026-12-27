module

public import MatchingRatio.Orbits

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

/-- Matchings covering precisely S. The ambient graph may be larger. -/
noncomputable def tiles (G : Edges V) (S : Finset V) :=
  (ensemble G).filter fun M => covered M = S

noncomputable def count (G : Edges V) (S : Finset V) := #(tiles G S)

theorem mem_tiles : M ∈ tiles G S ↔ M ∈ ensemble G ∧ covered M = S := mem_filter

theorem mem_tiles' : M ∈ tiles G S ↔ M ∈ ensemble G ∧ ∀ x, free M x ↔ x ∉ S := by
  rw [mem_tiles]
  simp only [free_iff,not_iff_not,Finset.ext_iff]

theorem in_cover (m : M ∈ tiles G S) (e : E ∈ M) : E ⊆ S := by
  rw [← (mem_tiles.mp m).2]
  exact fun _ hx => mem_biUnion.mpr ⟨E,e,hx⟩

theorem tile_ens (m : M ∈ tiles G S) : M ∈ ensemble G := (mem_tiles.mp m).1

theorem tile_mat (m : M ∈ tiles G S) : Matching M :=
  (mem_ensemble.mp (tile_ens m)).2

theorem tile_sub (m : M ∈ tiles G S) : M ⊆ G := (mem_ensemble.mp (tile_ens m)).1

theorem tile_free (m : M ∈ tiles G S) (x : V) : free M x ↔ x ∉ S := (mem_tiles'.mp m).2 x

theorem tile_count (g : Pairs G) (m : M ∈ tiles G S) : #S = 2 * #M := by
  rw [← (mem_tiles.mp m).2]
  exact twice (tile_mat m) (g.subset (tile_sub m))

theorem count_odd (g : Pairs G) (s : #S % 2 = 1) : count G S = 0 := by
  rw [count,card_eq_zero]
  exact eq_empty_of_forall_notMem fun _ m => by have := tile_count g m; omega

theorem erase_tile (m : M ∈ tiles G S) (e : E ∈ M) :
    M.erase E ∈ tiles G (S \ E) := by
  refine mem_tiles'.mpr ⟨mem_ensemble.mpr ⟨(erase_subset _ _).trans (tile_sub m),
    (tile_mat m).subset (erase_subset _ _)⟩,?_⟩
  intro x
  rw [mem_sdiff,← not_iff_not,not_not]
  constructor
  · intro a
    unfold free at a
    push Not at a
    obtain ⟨t,ht,hx⟩ := a
    obtain ⟨tn,tm⟩ := mem_erase.mp ht
    exact ⟨in_cover m tm hx,fun xe => tn (tile_mat m _ tm _ e x hx xe)⟩
  rintro ⟨xs,xe⟩ f
  apply ((tile_free m x).mp ?_) xs
  intro t ht xt
  exact f _ (mem_erase.mpr ⟨fun eq => xe (eq ▸ xt),ht⟩) xt

theorem insert_tile (e : ({x,y} : Finset V) ∈ G) (xs : x ∈ S) (ys : y ∈ S)
    (m : M ∈ tiles G (S \ {x,y})) : insert {x,y} M ∈ tiles G S := by
  have p := insert_pair (tile_mat m) ((tile_free m x).mpr (by simp)) ((tile_free m y).mpr (by simp))
  refine mem_tiles.mpr ⟨mem_ensemble.mpr ⟨insert_subset e (tile_sub m),p⟩,?_⟩
  have c := (mem_tiles.mp m).2
  unfold covered at c ⊢
  rw [biUnion_insert,c]
  change ({x,y} : Finset V) ∪ S \ {x,y} = S
  ext
  simp
  grind

theorem count_using (e : ({x,y} : Finset V) ∈ G) (xs : x ∈ S) (ys : y ∈ S) :
    #((tiles G S).filter fun M => {x,y} ∈ M) = count G (S \ {x,y}) := by
  unfold count
  apply card_bij (fun M _ => M.erase {x,y})
  · exact fun _ m => erase_tile (mem_filter.mp m).1 (mem_filter.mp m).2
  · intro M m N n eq
    simpa only [insert_erase (mem_filter.mp m).2,insert_erase (mem_filter.mp n).2] using
      congrArg (insert ({x,y} : Finset V)) eq
  intro M m
  have no : ({x,y} : Finset V) ∉ M := fun h =>
    (tile_free m x).mpr (by simp) _ h (by simp)
  exact ⟨insert {x,y} M,mem_filter.mpr ⟨insert_tile e xs ys m,mem_insert_self _ _⟩,
    erase_insert no⟩

end MatchingRatio
