module

public import PositiveDiameter.Support

public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V : Type*} [Fintype V] {G : V → V → Prop} {n c d : ℕ} {P : Profile V n}

private noncomputable def extraAt (P : Profile V n) (i : ℕ) :=
  P.extras.filter fun x => P.level x = i

private noncomputable def dirtyAt (P : Profile V n) (G : V → V → Prop) (i : ℕ) :=
  univ.filter fun x => P.level x = i ∧ ¬ P.Clean G x

private lemma level_count (hn : 3 ≤ n) (hf : P.Fits G) (hc : 1 ≤ c)
    (hcap : ∀ x, (block G x).card ≤ c) (i : ℕ) :
    (extraAt P i).card + 1 ≤ c + (dirtyAt P G i).card := by
  by_cases hem : (extraAt P i).Nonempty
  · obtain ⟨v, hv⟩ := hem
    obtain ⟨hm, he⟩ := mem_filter.mp hv
    have hk := Profile.extra_inside hm
    have hj : i - 1 ∈ range (n - 1) := mem_range.mpr (by omega)
    have hp : P.level (P.point (i - 1)) = i := (P.point_level hj).trans (by omega)
    let S := univ.filter fun x => P.level x = i ∧ P.Clean G x
    have hs : S.card ≤ c := by
      by_cases h : S.Nonempty
      · obtain ⟨x, hx⟩ := h
        obtain ⟨hx₁, hx₂⟩ := (mem_filter.mp hx).2
        apply le_trans _ (hcap x)
        apply card_le_card
        intro y hy
        obtain ⟨hy₁, hy₂⟩ := (mem_filter.mp hy).2
        exact mem_block.mpr ((clean_class hn hf (x := x) (by omega) hx₂).mpr
          ⟨hy₁.trans hx₁.symm, hy₂⟩)
      · simp [not_nonempty_iff_eq_empty.mp h]
    have hz : P.point (i - 1) ∉ extraAt P i := by
      intro h
      have hj' := mem_compl.mp (mem_filter.mp h).1
      exact hj' (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hj)))
    have hi : insert (P.point (i - 1)) (extraAt P i) ⊆ S ∪ dirtyAt P G i := by
      intro x hx
      have hl : P.level x = i := by
        rcases mem_insert.mp hx with e|e
        · rw [e, hp]
        · exact (mem_filter.mp e).2
      by_cases h : P.Clean G x
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hl, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hl, h⟩)
    have hl := (card_le_card hi).trans (card_union_le _ _)
    rw [card_insert_of_notMem hz] at hl
    omega
  · rw [not_nonempty_iff_eq_empty.mp hem, card_empty]
    omega

private lemma two_dirty (P : Profile V n) (G : V → V → Prop) (i : ℕ) :
    (dirtyAt P G i).card + (dirtyAt P G (i+1)).card ≤ 2 * (P.holes G).card := by
  have hd : Disjoint (dirtyAt P G i) (dirtyAt P G (i+1)) := by
    apply disjoint_left.mpr
    intro x hx hy
    have h₁ := (mem_filter.mp hx).2.1
    have h₂ := (mem_filter.mp hy).2.1
    omega
  rw [← card_union_of_disjoint hd]
  apply le_trans _ (dirty_count P G)
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with h|h <;>
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩

private lemma excess_split (P : Profile V n) (he : P.extras.Nonempty) :
    ∃ i, P.extras.card ≤ (extraAt P i).card + (extraAt P (i + 1)).card + P.gaps.card := by
  obtain ⟨x, hx, hh⟩ := P.extras.exists_min_image P.level he
  let i := P.level x
  let T := P.extras.filter fun v => i + 1 < P.level v
  have ht : T.card ≤ P.gaps.card := by
    apply card_le_card_of_injOn fun v => (x, v)
    · intro v hv
      exact gap_mem.mpr ⟨hx, mem_filter.mp hv⟩
    · exact fun _ _ _ _ hz => (Prod.mk.inj hz).2
  have hi : P.extras ⊆ extraAt P i ∪ extraAt P (i + 1) ∪ T := by
    intro y hy
    have hmin : i ≤ P.level y := hh y hy
    rcases (show P.level y = i ∨ P.level y = i + 1 ∨ i+1 < P.level y by omega) with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hy, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hy, h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hy, h⟩)
  exact ⟨i, ((card_le_card hi).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) ht)⟩

theorem capped_order (hn : 3 ≤ n) (hf : P.Fits G) (hc : 1 ≤ c)
    (hcap : ∀ x, (block G x).card ≤ c) :
    Fintype.card V + P.diag + 1 ≤ n + 2 * c + 2 * (P.holes G).card + P.gaps.card := by
  have ho := order P (by omega)
  by_cases he : P.extras.Nonempty
  · obtain ⟨i, hi⟩ := excess_split P he
    have h₁ := level_count hn hf hc hcap i
    have h₂ := level_count hn hf hc hcap (i+1)
    have hh := two_dirty P G i
    omega
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty] at ho
    omega

theorem core_bound (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) (hd : size G + d = upper (Fintype.card V) n)
    (hcap : ∀ x, (block G x).card ≤ d + 2) : Fintype.card V ≤ n + 4 * d + 3 := by
  obtain ⟨P, hf⟩ := profile_exists (by omega) hl h
  have he := deficit hn hm hf
  have hc := capped_order hn hf (by omega) hcap
  omega

end PositiveDiameter
