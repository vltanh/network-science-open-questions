module

public import MatchingRatio.TileProduct

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

theorem tiles_except (G : Edges V) (S e : Finset V) :
    tiles (G.erase e) S = (tiles G S).filter fun M => e ∉ M := by
  ext M
  simp only [mem_tiles,mem_filter,mem_ensemble]
  have sub : M ⊆ G.erase e ↔ M ⊆ G ∧ e ∉ M := by
    constructor
    · exact fun h => ⟨h.trans (erase_subset _ _),fun he => notMem_erase _ _ (h he)⟩
    exact fun h j hj => mem_erase.mpr ⟨fun eq => h.2 (eq ▸ hj),h.1 hj⟩
  rw [sub]
  tauto

theorem count_absent (G : Edges V) (n : ¬ E ⊆ S) :
    count (G.erase E) S = count G S := by
  unfold count
  rw [tiles_except,filter_eq_self.mpr]
  exact fun _ m e => n (in_cover m e)

theorem count_split (e : ({x,y} : Finset V) ∈ G) (xs : x ∈ S) (ys : y ∈ S) :
    count G S = count G (S \ {x,y}) + count (G.erase {x,y}) S := by
  rw [← count_using e xs ys,count,count,tiles_except,card_filter_add_card_filter_not]

theorem count_bridge (g : Pairs G) (d : Disjoint S T) (xs : x ∈ S) (yt : y ∈ T)
    (e : ({x,y} : Finset V) ∈ G) (sep : Apart (G.erase {x,y}) S T) :
    count G (S ∪ T) = count G (S.erase x) * count G (T.erase y) + count G S * count G T := by
  have xn : x ∉ T := disjoint_left.mp d xs
  have yn : y ∉ S := disjoint_right.mp d yt
  have red : (S ∪ T) \ {x,y} = S.erase x ∪ T.erase y := by
    ext
    simp
    grind
  have sub : Apart (G.erase {x,y}) (S.erase x) (T.erase y) :=
    fun _ a _ b => sep _ (mem_of_mem_erase a) _ (mem_of_mem_erase b)
  have d' : Disjoint (S.erase x) (T.erase y) := d.mono (erase_subset _ _) (erase_subset _ _)
  have g' := g.subset (erase_subset {x,y} G)
  rw [count_split e (mem_union_left T xs) (mem_union_right S yt),red,sep.count_mul g' d,
    ← count_absent G (show ¬ ({x,y} : Finset V) ⊆ S.erase x ∪ T.erase y by
        intro h
        have := h (show x ∈ ({x,y} : Finset V) by simp)
        simp [xn] at this),
    sub.count_mul g' d',
    count_absent G (show ¬ ({x,y} : Finset V) ⊆ S.erase x from
      fun h => notMem_erase _ _ (h (by simp))),
    count_absent G (show ¬ ({x,y} : Finset V) ⊆ T.erase y from
      fun h => notMem_erase _ _ (h (by simp))),
    count_absent G (show ¬ ({x,y} : Finset V) ⊆ S from fun h => yn (h (by simp))),
    count_absent G (show ¬ ({x,y} : Finset V) ⊆ T from fun h => xn (h (by simp)))]

end MatchingRatio
