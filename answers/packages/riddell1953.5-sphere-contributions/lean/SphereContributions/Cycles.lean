module

public import SphereContributions.Bounds

/-! Support of the fixed-size sum via a spanning cycle. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

variable {n m : ℕ} {S T : Finset (Vertex n)}

theorem bonds_card (n : ℕ) : #(bonds n) = (n+1).choose 2 := by
  simpa [bonds, Vertex] using (card_product_filter_lt (s := (univ : Finset (Vertex n))))

private def rim (n : ℕ) : Graph n :=
  insert (0, Fin.last n) (univ.image (fun i : Fin n => (i.castSucc, i.succ)))

private theorem gap (avoid : Disjoint (crossing S T) (rim n))
    {i j : Vertex n} (hi : i ∈ S) (hj : j ∈ T) (ij : i < j) :
    ∃ z ∉ S ∪ T, i < z ∧ z < j := by
  let R := T.filter fun v => i < v
  have bn : j ∈ R := mem_filter.mpr ⟨hj, ij⟩
  let v := R.min' ⟨j,bn⟩
  have hv : v ∈ R := min'_mem _ _
  have vt : v ∈ T := (mem_filter.mp hv).1
  have iv : i < v := (mem_filter.mp hv).2
  have vj : v ≤ j := min'_le _ _ bn
  have hvn : v.val < n+1 := v.isLt
  have hiv : i.val < v.val := iv
  let k : Fin n := ⟨v.val-1, by omega⟩
  let z := k.castSucc
  have kz : k.succ = v := by ext; simp [k]; omega
  have zv : z < v := by rw [← kz]; exact Fin.castSucc_lt_succ
  have iz : i ≤ z := by change i.val ≤ v.val-1; omega
  have notS : z ∉ S := by
    intro hz
    refine not_disjoint_iff.mpr ⟨(z,v),?_,?_⟩ avoid
    · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, zv⟩, .inl ⟨hz,vt⟩⟩
    · exact mem_insert_of_mem (mem_image.mpr ⟨k, mem_univ _, by rw [kz]⟩)
  have iz' := lt_of_le_of_ne iz (fun b => notS (b ▸ hi))
  have notT : z ∉ T := by
    intro hz
    exact not_le_of_gt zv (show v ≤ z from min'_le _ _ (mem_filter.mpr ⟨hz,iz'⟩ : z ∈ R))
  exact ⟨z, notMem_union.mpr ⟨notS,notT⟩, iz', zv.trans_le vj⟩

private theorem rev_cross (S T : Finset (Vertex n)) : crossing S T = crossing T S := by
  ext e
  simp only [crossing, mem_filter]
  tauto

private theorem meet (dis : Disjoint S T) (hs : n ≤ #(S ∪ T))
    {i j : Vertex n} (hi : i ∈ S) (hj : j ∈ T) (ij : i < j) :
    ¬ Disjoint (crossing S T) (rim n) := by
  intro h
  have hrev := h
  rw [rev_cross] at hrev
  have card : #(univ \ (S ∪ T)) ≤ 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    simp [Vertex]
    omega
  obtain ⟨z,hz,iz,zj⟩ := gap h hi hj ij
  have eq (v : Vertex n) (hv : v ∉ S ∪ T) : v = z :=
    card_le_one_iff.mp card (mem_sdiff.mpr ⟨mem_univ _,hv⟩)
      (mem_sdiff.mpr ⟨mem_univ _,hz⟩)
  have zo : (0 : Vertex n) ∈ S := by
    have : (0 : Vertex n) ∈ S ∪ T := by
      by_contra h0
      exact (lt_of_le_of_lt (Fin.zero_le i) iz).ne (eq _ h0)
    rcases mem_union.mp this with h0 | h0
    · exact h0
    · have lt : (0 : Vertex n) < i :=
        lt_of_le_of_ne (Fin.zero_le _) (fun b => disjoint_left.mp dis hi (b ▸ h0))
      obtain ⟨v,hv,_,vi⟩ := gap hrev h0 hi lt
      rw [union_comm] at hv
      exact False.elim ((vi.trans iz).ne (eq _ hv))
  have last : Fin.last n ∈ T := by
    have : Fin.last n ∈ S ∪ T := by
      by_contra hl
      exact (zj.trans_le (Fin.le_last _)).ne (eq _ hl).symm
    rcases mem_union.mp this with hl | hl
    · have lt : j < Fin.last n :=
        lt_of_le_of_ne (Fin.le_last _) (fun b => disjoint_left.mp dis hl (b ▸ hj))
      obtain ⟨v,hv,jv,_⟩ := gap hrev hj hl lt
      rw [union_comm] at hv
      exact False.elim ((zj.trans jv).ne (eq _ hv).symm)
    · exact hl
  have lt : (0 : Vertex n) < Fin.last n :=
    (lt_of_le_of_lt (Fin.zero_le i) ij).trans_le (Fin.le_last _)
  exact not_disjoint_iff.mpr ⟨(0, Fin.last n),
    (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,lt⟩,.inl ⟨zo,last⟩⟩), mem_insert_self _ _⟩ h

private theorem hit_rim (n : ℕ) : hits (cuts n) (rim n) := by
  intro C hC
  obtain ⟨S,T,⟨i,hi⟩,⟨j,hj⟩,dis,hs,rfl⟩ := (mem_filter.mp hC).2
  rcases (show i ≠ j from fun eq => disjoint_left.mp dis hi (eq.symm ▸ hj)).lt_or_gt with h | h
  · exact meet dis hs hi hj h
  · rw [rev_cross]
    rw [union_comm] at hs
    exact meet dis.symm hs hj hi h

/-- Every feasible edge count admits a star. -/
theorem stars_nonempty (hn : 2 ≤ n) (hm : n+1 ≤ m) (hN : m ≤ (n+1).choose 2) :
    (stars n m).Nonempty := by
  have hs : rim n ⊆ bonds n := by
    intro e he
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp he with rfl | h
    · exact show 0 < n by omega
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact Fin.castSucc_lt_succ
  have hc : #(rim n) ≤ n+1 := by
    apply le_trans (card_insert_le _ _)
    apply Nat.add_le_add_right
    exact card_image_le.trans (by simp)
  obtain ⟨K,hk,bk,ek⟩ := exists_subsuperset_card_eq hs (hc.trans hm) ((bonds_card n).symm ▸ hN)
  exact ⟨K,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨bk,ek⟩,
    fun C hC h => hit_rim n _ hC (h.mono_right hk)⟩⟩

end

end SphereContributions
