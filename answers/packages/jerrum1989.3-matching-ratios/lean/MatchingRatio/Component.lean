module

public import MatchingRatio.Gap

@[expose] public section

open Finset

namespace MatchingRatio

variable {V : Type*} [DecidableEq V] [Fintype V] {G M N : Edges V} {b : Finset V → ℝ} {K : ℝ}
    {A B D E H S T : Finset V} {u v w x y z : V}

variable {F : Edges V}

def missed (M : Edges V) : Finset V := univ \ covered M

theorem mem_missed : x ∈ missed M ↔ free M x := by simp [missed,free_iff]

theorem restricted_state (m : M ∈ ensemble G) (F : Edges V) :
    M ∩ F ∈ states F (missed (M ∩ F)) :=
  mem_states.mpr ⟨mem_ensemble.mpr ⟨inter_subset_right,(mem_ensemble.mp m).2.subset
    inter_subset_left⟩,fun _ => mem_missed.symm⟩

theorem component_pair (g : Pairs F) (m : M ∈ ensemble G) (n : N ∈ ensemble G)
    (s : #(N ∩ F) < #(M ∩ F)) :
    ∃ S x y, x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ y ∈ cluster F x ∧
      Closed (M ∩ F ∪ N ∩ F) S ∧
      (∀ t ∈ S, ¬ free (M ∩ F) t) ∧
      (∀ t ∈ S, free (N ∩ F) t ↔ t ∈ ({x,y} : Finset V)) := by
  let I := M ∩ F
  let J := N ∩ F
  have i := restricted_state m F
  have j := restricted_state n F
  have ip := g.subset (state_sub i)
  have jp := g.subset (state_sub j)
  obtain ⟨v,_,lt⟩ := find_surplus ip jp (full_closed (I ∪ J)) (by simpa [inside,I,J])
  let S := cluster (I ∪ J) v
  have c : Closed (I ∪ J) S := cluster_closed _ _
  have d := cluster_count g i j v
  have a := (c.mono subset_union_left).count ip (state_self i)
  have b := (c.mono subset_union_right).count jp (state_self j)
  have ai : #(missed I ∩ S) = 0 := by dsimp [S,I,J] at *; omega
  have bj : #(missed J ∩ S) = 2 := by dsimp [S,I,J] at *; omega
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp bj
  have xy : ({x,y} : Finset V) ⊆ S := eq ▸ inter_subset_right
  have xs := xy (mem_insert_self _ _)
  have ys := xy (mem_insert_of_mem (mem_singleton_self _))
  have join : I ∪ J ⊆ F := union_subset (state_sub i) (state_sub j)
  have xv := reverse_cluster xs
  have yx : y ∈ cluster (I ∪ J) x := cluster_sub (cluster_closed _ _) xv ys
  refine ⟨S,x,y,xs,ys,ne,cluster_sub ((cluster_closed _ _).mono join)
    (cluster_center _ x) yx,c,?_,?_⟩
  · intro t ts f
    have r : 0 < #(missed I ∩ S) := card_pos.mpr ⟨t,mem_inter.mpr ⟨mem_missed.mpr f,ts⟩⟩
    exact (Nat.ne_of_gt r) ai
  intro t ts
  rw [← eq,mem_inter,mem_missed,and_iff_left ts]

end MatchingRatio
