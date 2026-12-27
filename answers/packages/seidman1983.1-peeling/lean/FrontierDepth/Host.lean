module

public import FrontierDepth.Process
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FrontierDepth

variable {A V : Type} [Fintype A] [Fintype V] {H : SimpleGraph A} {G : SimpleGraph V}
  {s : A → ℕ} {k t : ℕ} {b : Bool} {f : A → V}

/-- Join the pattern to a clique, using an initial segment of clique neighbors at each x. -/
def host (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) : SimpleGraph (Fin (k + 1) ⊕ A) where
  Adj
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr x => i.val < s x
    | .inr x, .inl i => i.val < s x
    | .inr x, .inr y => H.Adj x y
  symm := by
    constructor
    rintro (i|x) (j|y) h
    · exact Ne.symm h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm h
  loopless := by
    constructor
    rintro (i|x)
    · exact fun h ↦ h rfl
    · exact H.loopless.irrefl x

def layer (k : ℕ) (S : Finset A) := (univ : Finset (Fin (k + 1))).disjSum S

omit [Fintype A] in
theorem clique_count (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (S : Finset A)
    (i : Fin (k + 1)) : k ≤ count (host H s k) (layer k S) (Sum.inl i) := by
  let C := ((univ : Finset (Fin (k + 1))).erase i).map (Function.Embedding.inl (β := A))
  have sz : #C = k := by simp [C]
  have sub : C ⊆ (layer k S).filter ((host H s k).Adj (Sum.inl i)) := by
    intro x h
    obtain ⟨j,hj,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨inl_mem_disjSum.mpr (mem_univ _),(mem_erase.mp hj).1.symm⟩
  exact sz.ge.trans (card_le_card sub)

omit [Fintype A] in
theorem outside_count (H : SimpleGraph A) (S : Finset A) (x : A) (u : s x ≤ k) :
    count (host H s k) (layer k S) (Sum.inr x) = s x + count H S x := by
  let q : Fin (k + 1) := ⟨s x,by omega⟩
  have eq : (layer k S).filter ((host H s k).Adj (Sum.inr x)) =
      (Iio q).disjSum (S.filter (H.Adj x)) := by
    ext v
    rcases v with i | y
    · rw [mem_filter,inl_mem_disjSum,mem_Iio]
      exact and_iff_right (inl_mem_disjSum.mpr (mem_univ _))
    · rw [mem_filter,inr_mem_disjSum,mem_filter,layer,inr_mem_disjSum]
      exact Iff.rfl
  unfold count
  rw [eq,card_disjSum,Fin.card_Iio]

omit [Fintype A] in
theorem host_step (H : SimpleGraph A) (u : ∀ x, s x ≤ k) {j : ℕ} (jk : j ≤ k)
    (S : Finset A) :
    step (host H s k) 0 j (layer k S) = layer k (step H s j S) := by
  ext v
  rcases v with i | x
  · have le := jk.trans (clique_count H s k S i)
    simp only [mem_step,Pi.zero_apply,zero_add,le,and_true]
    simp [layer]
  · rw [mem_step,outside_count H S x (u x)]
    simp only [Pi.zero_apply,zero_add,layer,inr_mem_disjSum,mem_step]

theorem host_core (H : SimpleGraph A) (u : ∀ x, s x ≤ k) {j : ℕ} (jk : j ≤ k) :
    core (host H s k) j = layer k (weighted H s j) := by
  let G := host H s k
  let T := (core G j).toRight
  apply Subset.antisymm
  · have h : core G j ⊆ layer k T := subset_disjSum.mpr ⟨subset_univ _,Subset.rfl⟩
    have t := step_mono (host H s k) 0 j h
    change step G 0 j (weighted G 0 j) ⊆ _ at t
    rw [pass_iff.mp (weighted_pass G 0 j),host_step H u jk] at t
    have eq := Subset.antisymm (show step H s j T ⊆ T from filter_subset ..)
      (subset_disjSum.mp t).2
    exact subset_disjSum.mpr ⟨subset_univ _,(pass_iff.mpr eq).subset⟩
  · apply Pass.subset
    rw [pass_iff,host_step H u jk,pass_iff.mp (weighted_pass H s j)]

end FrontierDepth
