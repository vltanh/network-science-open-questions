module

public import MatchingRatio.Witness

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

variable {i j : V}

open scoped Classical in
theorem Model.witness_cost (h : Model G b K) (A : Finset V) (x y i j : V) :
    (∑ p ∈ both G ∅ A with Witness A x y i j p, pair G b p) ≤
      K^2 * (C G b x y * ratio G b (markedSet A x y i j \ {x,y})) := by
  let D := markedSet A x y i j
  have sub : ({x,y} : Finset V) ⊆ D := by simp [D,markedSet,insert_subset_iff]
  have ch : toggle D {x,y} = D \ {x,y} := by
    ext t
    simp only [toggle,mem_sdiff,mem_union]
    have k : t ∈ ({x,y} : Finset V) → t ∈ D := fun m => sub m
    tauto
  have bound := h.pick_cost (A := ∅) (B := D) (disjoint_empty_left _) {x,y}
  rw [empty_union,ch,show toggle ∅ {x,y} = {x,y} by simp [toggle]] at bound
  apply le_trans _ (mul_le_mul_of_nonneg_left bound (sq_nonneg K))
  rw [mul_sum]
  apply push_sum (fun p : Edges V × Edges V => (p.1,prune p.2 x y i j))
  · intro p m
    obtain ⟨w,r,s,c⟩ := mem_filter.mp m
    obtain ⟨mm,nn⟩ := mem_product.mp w
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mm,prune_state nn r s⟩,c⟩
  · intro p m q n eq
    obtain ⟨_,r,s,_⟩ := mem_filter.mp m
    obtain ⟨_,t,w,_⟩ := mem_filter.mp n
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact Prod.ext a (prune_inj r s t w b)
  · intro p m
    obtain ⟨w,r,s,_⟩ := mem_filter.mp m
    obtain ⟨mm,nn⟩ := mem_product.mp w
    change wt G b p.1 * wt G b p.2 ≤ K^2 * (wt G b p.1 * wt G b (prune p.2 x y i j))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.prune_wt nn r s) (h.wt_nn (state_ens mm))
  exact fun _ w => mul_nonneg (sq_nonneg _) (h.pair_nn (mem_filter.mp w).1)

end MatchingRatio
