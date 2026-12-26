module

public import UnlabelledBlocks.Chains

/-! Finite support in the order variable and its relation to the moved-vertex restriction. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

variable {n r m : ℕ}

/-- The connected count satisfies the minimum-degree restriction. -/
theorem survives_degree {X : Graph n} (hr : r < n) (hX : Survives X r) (i : Fin n) :
    r ≤ #{e ∈ X | i ∈ e} := by
  let U := univ.erase i
  let N := {j ∈ U | ({i,j} : Finset (Fin n)) ∈ X}
  have hn : #N ≤ #{e ∈ X | i ∈ e} := by
    refine card_le_card_of_injOn (fun j => {i, j}) ?_ ?_
    · exact fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).2, mem_insert_self _ _⟩
    · intro j hj k _ he
      change ({i, j} : Finset (Fin n)) = {i, k} at he
      have hji := (mem_erase.mp (mem_filter.mp hj).1).1
      have hmem : j ∈ ({i, k} : Finset (Fin n)) := by
        rw [← he]
        simp
      exact mem_singleton.mp ((mem_insert.mp hmem).resolve_left hji)
  refine le_trans ?_ hn
  by_contra! hl
  have hU : #U = n-1 := by rw [card_erase_of_mem (mem_univ i), card_fin]
  have hv : #(U \ N) = n - 1 - #N :=
    (card_sdiff_of_subset (filter_subset _ _)).trans (by rw [hU])
  have hd : Disjoint {i} (U \ N) := disjoint_singleton_left.mpr
    (fun hi => (mem_erase.mp (mem_sdiff.mp hi).1).1 rfl)
  obtain ⟨x, hx, j, hj, he⟩ := hits_iff.mp ((survives_iff hr X).mp hX)
    {i} (U \ N) (singleton_nonempty _) (card_pos.mp (by omega))
    hd (by rw [card_singleton]; omega)
  rw [mem_singleton.mp hx] at he
  exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1, he⟩)

/-- A fixed connected graph is among the graphs in the external-orbit estimate. -/
theorem fixed_subset (hr : r < n) (m : ℕ) (g : Equiv.Perm (Fin n)) :
    {X ∈ (pairs n).powersetCard m | Survives X r ∧ g • X = X} ⊆
      protectedGraphs g m r := by
  intro X h
  obtain ⟨hm, hs, hg⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hm, hg, fun i _ => survives_degree hr hs i⟩

/-- The handshaking bound makes the sum over orders finite for r positive. -/
theorem outside_support (hr : r < n) (hm : 2*m < n*r) :
    connectedCount n m r = 0 := by
  unfold connectedCount
  rw [card_eq_zero, image_eq_empty]
  apply eq_empty_iff_forall_notMem.mpr
  intro X h
  obtain ⟨hg, hs⟩ := mem_filter.mp h
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hg
  have hdeg := le_sum_card_inter (s := univ) (B := X)
    (fun i _ => survives_degree hr hs i)
  rw [card_fin] at hdeg
  apply hm.not_ge (hdeg.trans ?_)
  calc
    _ = ∑ _e ∈ X, 2 := by
      refine sum_congr rfl fun e he => ?_
      rw [univ_inter]
      exact (mem_powersetCard.mp (hsub he)).2
    _ ≤ _ := by rw [sum_const, hcard, smul_eq_mul, mul_comm]

end

end UnlabelledBlocks
