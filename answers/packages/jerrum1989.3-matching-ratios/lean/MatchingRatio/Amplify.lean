module

public import MatchingRatio.Half

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

variable {a c d e i j : V}

theorem Half.oddCut (h : Half G S x a c u v) :
    c ∈ S.erase x ∧ #((S.erase x).erase c) % 2 = 1 := by
  have ne := h.distinct
  simp at ne
  have ce : c ∈ S.erase x := mem_erase.mpr ⟨by grind,h.right⟩
  refine ⟨ce,?_⟩
  have cp := card_pos.mpr (show (S.erase x).Nonempty from ⟨c,ce⟩)
  rw [card_erase_of_mem h.left] at cp
  have := h.odd
  rw [card_erase_of_mem ce,card_erase_of_mem h.left]
  omega

/-- Matchings on the compound graph and on its complement of the terminal pair.
    The two cores and their port counts may differ. -/
theorem amplify (g : Pairs G) (dis : Disjoint S T)
    (h : Half G S x a c u v) (k : Half G T y e d i j)
    (ed : ({c,d} : Finset V) ∈ G) (sep : Apart (G.erase {c,d}) S T) :
    count G (S ∪ T) = count G (core S x a c) * count G (core T y e d) ∧
    count G ((S ∪ T) \ {x,y}) =
      4 * count G (core S x a c \ {u,v}) * count G (core T y e d \ {i,j}) := by
  constructor
  · rw [count_bridge g dis h.right k.right ed sep,count_odd g h.odd,
      zero_mul,add_zero,h.close g,k.close g]
  have xn := disjoint_left.mp dis h.left
  have yn := disjoint_right.mp dis k.left
  have red : (S ∪ T) \ {x,y} = S.erase x ∪ T.erase y := by
    ext
    simp
    grind
  have sub : Apart (G.erase {c,d}) (S.erase x) (T.erase y) :=
    fun _ m _ n => sep _ (mem_of_mem_erase m) _ (mem_of_mem_erase n)
  have dis' := dis.mono (erase_subset x _) (erase_subset y _)
  rw [red,count_bridge g dis' h.oddCut.1 k.oddCut.1 ed sub,count_odd g h.oddCut.2,
    zero_mul,zero_add,h.expose g,k.expose g]
  ring

variable [Fintype V]

theorem unweighted (G : Edges V) (S : Finset V) :
    Z G (fun _ => 1) S = count G (univ \ S) := by
  have q : states G S = tiles G (univ \ S) := by
    ext M
    rw [mem_states,mem_tiles']
    simp
  simp [Z,q,mass,count]

theorem pair_ratio (G : Edges V) (x y : V) :
    C G (fun _ => 1) x y =
      (count G (univ \ {x,y}) : ℝ) / count G univ := by
  simp [C,ratio_eq,unweighted]

theorem pair_lower (G : Edges V) (ne : x ≠ y) :
    (count G (univ \ {x,y}) : ℝ) / count G univ ≤ near G (fun _ => 1) := by
  rw [near,unweighted,sdiff_empty]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have sub : states G {x,y} ⊆ (ensemble G).filter fun M => #(missed M) = 2 := by
    rw [state_iff]
    intro M m
    obtain ⟨mm,me⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mm,by simp [me,ne]⟩
  rw [← unweighted G {x,y}]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by simp [mass])

end MatchingRatio
