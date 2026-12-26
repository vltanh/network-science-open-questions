module

public import UnlabelledBlocks.Counts

/-! External pair orbits and the sharp singleton bound for a permutation. -/

@[expose] public section

namespace UnlabelledBlocks

open Finset
open scoped BigOperators Classical Pointwise

noncomputable section

variable {n m r : ℕ} {g : Equiv.Perm (Fin n)} {e : Finset (Fin n)}

theorem card_internal (g : Equiv.Perm (Fin n)) :
    #(internal g) = (n - #(moved g)).choose 2 := by
  rw [internal, card_powersetCard, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin]

theorem internal_stable (g : Equiv.Perm (Fin n)) : g • internal g = internal g := by
  have h : g • (univ \ moved g) = (univ \ moved g) := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_smul_finset])
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_smul_finset.mp hi
    have hf : g • j = j := by simpa [moved] using hj
    rw [hf]
    exact hj
  refine eq_of_subset_of_card_le ?_ (by rw [card_smul_finset])
  intro e he
  obtain ⟨d, hd, rfl⟩ := mem_smul_finset.mp he
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hd
  exact mem_powersetCard.mpr ⟨(smul_finset_subset_smul_finset_iff.mpr hsub :
    g • d ⊆ g • (univ \ moved g)).trans h.subset, (card_smul_finset _ _).trans hcard⟩

theorem external_stable (g : Equiv.Perm (Fin n)) : g • external g = external g := by
  rw [external, smul_finset_sdiff, relabel_pairs, internal_stable]

theorem external_pair (h : e ∈ external g) :
    ∃ i ∈ moved g, ∃ j, i ≠ j ∧ e = {i, j} := by
  obtain ⟨hp, hi⟩ := mem_sdiff.mp h
  have he := (mem_powersetCard.mp hp).2
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he
  by_cases hu : u ∈ moved g
  · exact ⟨u, hu, v, huv, rfl⟩
  by_cases hv : v ∈ moved g
  · exact ⟨v, hv, u, huv.symm, pair_comm _ _⟩
  apply False.elim (hi (mem_powersetCard.mpr ⟨?_, he⟩))
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_sdiff.mpr ⟨mem_univ _, hu⟩
  · rw [mem_singleton.mp hx]
    exact mem_sdiff.mpr ⟨mem_univ _, hv⟩

theorem card_outerCycles (g : Equiv.Perm (Fin n)) :
    #(outerCycles g) ≤ #(moved g) * n := by
  have hs : external g ⊆ crossEdges (moved g) univ := by
    intro e he
    obtain ⟨i, hi, j, _, rfl⟩ := external_pair he
    exact mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hi, mem_univ j⟩, rfl⟩
  exact card_image_le.trans ((card_le_card hs).trans (card_image_le.trans
    (by rw [card_product, card_univ, Fintype.card_fin])))

private theorem fixed_external (he : e ∈ external g) (hf : g • e = e) :
    e ⊆ moved g ∧ ∀ i ∈ e, e = {i, g • i} := by
  obtain ⟨i, hi, j, hij, rfl⟩ := external_pair he
  have gi : g • i ≠ i := (mem_filter.mp hi).2
  have hi' : g • i ∈ ({i, j} : Finset (Fin n)) :=
    hf ▸ smul_mem_smul_finset (a := g) (mem_insert_self i {j})
  have hgi := mem_singleton.mp ((mem_insert.mp hi').resolve_left gi)
  have hj : g • j ≠ j := fun h => hij (g.injective (hgi.trans h.symm))
  have hj' : g • j ∈ ({i, j} : Finset (Fin n)) :=
    hf ▸ smul_mem_smul_finset (a := g) (show j ∈ ({i, j} : Finset (Fin n)) by simp)
  have hgj := (mem_insert.mp hj').resolve_right (fun hx => hj (mem_singleton.mp hx))
  constructor
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hi
    · rw [mem_singleton.mp hx]
      exact mem_filter.mpr ⟨mem_univ _, hj⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rw [hgi]
    · rw [mem_singleton.mp hx, hgj, pair_comm]

/-- A fixed external edge is a transposition. Such pairs are disjoint. -/
theorem single_orbit_bound (g : Equiv.Perm (Fin n)) :
    2 * #{O ∈ outerCycles g | #O = 1} ≤ #(moved g) := by
  let P := {e ∈ external g | g • e = e}
  have hsub : {O ∈ outerCycles g | #O = 1} ⊆ P.image (fun e => {e}) := by
    intro O hO
    obtain ⟨hm, hcard⟩ := mem_filter.mp hO
    obtain ⟨e, he, rfl⟩ := mem_image.mp hm
    let C := copies (Subgroup.zpowers g) e
    have hce : C = {e} := eq_of_subset_of_card_le
      (s := {e}) (t := C) (singleton_subset_iff.mpr (self_mem_copies _ _))
      (by rw [card_singleton]; exact hcard.le) |>.symm
    have hge : g • e ∈ C := mem_copies.mpr (MulAction.mem_orbit_iff.mpr
      ⟨⟨g, Subgroup.mem_zpowers g⟩, rfl⟩)
    rw [hce, mem_singleton] at hge
    exact mem_image.mpr ⟨e, mem_filter.mpr ⟨he, hge⟩, hce.symm⟩
  have hdis : (P : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro a ha b hb hne
    obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
    exact disjoint_left.mpr fun i hi hj =>
      hne (((fixed_external ha1 ha2).2 i hi).trans ((fixed_external hb1 hb2).2 i hj).symm)
  have hu : P.biUnion id ⊆ moved g := by
    refine biUnion_subset.mpr fun a ha => ?_
    exact (fixed_external (mem_filter.mp ha).1 (mem_filter.mp ha).2).1
  calc
    _ ≤ 2 * #P := Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_image_le)
    _ = ∑ _e ∈ P, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ = ∑ e ∈ P, #(id e) := by
      refine sum_congr rfl fun e he => ?_
      exact (mem_powersetCard.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2.symm
    _ = #(P.biUnion id) := (card_biUnion hdis).symm
    _ ≤ _ := card_le_card hu

end

end UnlabelledBlocks
