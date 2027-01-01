module

public import CliqueSubdivisions.ShortFront

@[expose] public section

namespace CliqueSubdivisions.Short.Advance

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

open Arms (rest fibre mem_fibre rest_iff)

variable {I α : Type} [DecidableEq I] {i j : I} {F : α → Finset I}

lemma rest_sub (U : Finset I) (i j : I) : rest U i j ⊆ U :=
  (erase_subset _ _).trans (erase_subset _ _)

lemma rest_mono {U V : Finset I} (h : U ⊆ V) (i j : I) :
    rest U i j ⊆ rest V i j := erase_subset_erase _ (erase_subset_erase _ h)

lemma rest_smaller {U : Finset I} (hi : i ∈ U) (j : I) : (rest U i j).card < U.card :=
  (card_erase_le).trans_lt (card_lt_card (erase_ssubset hi))

/-- A collision consumes a shallow slot. Surviving deep slots are a subset of the old ones. -/
lemma rest_layer {S A : Finset I} {h : ℕ} (hs : S ⊆ A) (hi : i ∈ S)
    (hc : A.card = S.card + h) (j : I) :
    ∃ h', (rest A i j).card = (rest S i j).card + h' ∧
      h' ≤ h ∧ (rest A i j).card + h < A.card + h' := by
  have hsub : rest A i j \ rest S i j ⊆ A \ S := by
    intro x hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hxj,hxi,hx⟩ := rest_iff.mp ha
    exact mem_sdiff.mpr ⟨hx,fun h => hn (rest_iff.mpr ⟨hxj,hxi,h⟩)⟩
  have he := card_le_card hsub
  rw [card_sdiff_of_subset (rest_mono hs _ _),card_sdiff_of_subset hs] at he
  have hm := card_le_card (rest_mono hs i j)
  have hl := rest_smaller hi j
  exact ⟨(rest A i j).card - (rest S i j).card,by omega,by omega,by omega⟩

lemma rest_total [Fintype α] (hf : ∀ b c, b ≠ c → Disjoint (F b) (F c)) (i j : I) :
    ∑ b, (F b).card ≤ (∑ b, (rest (F b) i j).card) + 2 := by
  have h : rest (univ.biUnion F) i j ⊆ univ.biUnion fun b => rest (F b) i j := by
    intro x hx
    obtain ⟨hxj,hxi,hx⟩ := rest_iff.mp hx
    obtain ⟨b,hb,hm⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨b,hb,rest_iff.mpr ⟨hxj,hxi,hm⟩⟩
  rw [← card_biUnion (t := F) (fun b _ c _ => hf b c)]
  exact (Arms.card_lower _ i j).trans
    (Nat.add_le_add_right ((card_le_card h).trans card_biUnion_le) _)

variable {Ω V : Type} [DecidableEq V] [Fintype I]
  {H : Finset Ω} {R U : Finset I} {P : Ω → I → I} {f : I → V} {root : α → I}
  {L : V → Option α} {D T : ℕ}

omit [DecidableEq I] in
lemma clean_iff (hj : j ∈ U) : j ∈ clean f U ↔ (fibre f (f j)).card = 2 :=
  mem_filter.trans (and_iff_right hj)

lemma mem_big : j ∈ big f U ↔ j ∈ U ∧ (fibre f (f j)).card ≠ 2 := by
  refine mem_sdiff.trans ?_
  exact and_congr_right fun hj => not_congr (clean_iff hj)

lemma big_iff (hj : j ∈ U) : j ∈ big f U ↔ (fibre f (f j)).card ≠ 2 :=
  mem_big.trans (and_iff_right hj)

lemma choose_slots (hr : Ready D T f root P H R U L F) (hj : j ∈ U) :
    ∃ X ⊆ (fibre f (f j)).erase j, X.card = 1 + (if j ∈ big f U then 1 else 0) := by
  apply exists_subset_card_eq
  rw [card_erase_of_mem (mem_fibre.mpr rfl)]
  have hm := hr.many j hj
  split
  · have hn := (big_iff hj).mp ‹j ∈ big f U›
    omega
  omega

lemma unused_counts (hr : Ready D T f root P H R U L F)
    (hi : i ∈ R) (hj : j ∈ R.erase i) (hu : j ∈ U) :
    let U' := U \ fibre f (f j)
    (rest R i j).card + U.card ≤ R.card + U'.card + (if j ∈ big f U then D else 0) ∧
      (big f U).card ≤ (big f U').card + (if j ∈ big f U then D else 0) ∧
      (big f U').card ≤ (big f U).card := by
  have hg : big f (U \ fibre f (f j)) = big f U \ fibre f (f j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hm,hb⟩ := mem_big.mp hx
      obtain ⟨hu,hf⟩ := mem_sdiff.mp hm
      exact mem_sdiff.mpr ⟨mem_big.mpr ⟨hu,hb⟩,hf⟩
    intro hx
    obtain ⟨hm,hf⟩ := mem_sdiff.mp hx
    obtain ⟨hu,hb⟩ := mem_big.mp hm
    exact mem_big.mpr ⟨mem_sdiff.mpr ⟨hu,hf⟩,hb⟩
  dsimp only
  rw [hg,card_sdiff_of_subset (hr.full _ hu)]
  have he := Arms.rest_card hi hj
  have hd := hr.few _ hu
  by_cases hb : j ∈ big f U
  · rw [ite_eq_left hb]
    exact ⟨by omega,(card_le_card_sdiff_add_card).trans (Nat.add_le_add_left hd _),
      card_le_card sdiff_subset⟩
  have hm := not_not.mp (mt (big_iff hu).mpr hb)
  have hf : Disjoint (big f U) (fibre f (f j)) := by
    intro s hs ht x hx
    have hx' := hs hx
    have hxj := mem_fibre.mp (ht hx)
    exact ((big_iff (mem_sdiff.mp hx').1).mp hx' (by rw [hxj,hm])).elim
  rw [ite_eq_right hb,sdiff_eq_self_of_disjoint hf]
  exact ⟨by omega,by omega,le_rfl⟩

end

end CliqueSubdivisions.Short.Advance
