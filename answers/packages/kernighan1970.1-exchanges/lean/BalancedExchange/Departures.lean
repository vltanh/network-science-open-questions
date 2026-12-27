module

public import BalancedExchange.LayerMove

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {n : ℕ}
  {f : Fin n → B} {a : Fin (n-1)} {s t : Fin n}
  {p q : Lane n B → Option B}

theorem Filled.member (h : Filled f a q) (x : Lane n B) :
    q x = none ↔ x = lastLeaf f a ∨ (x ≠ Sum.inr a ∧ initial x = none) := by
  rw [← in_block, h.1]
  simp only [mem_insert, mem_erase, in_block]

theorem Filled.exit (h : Filled f a q) : q (Sum.inr a) ≠ none := by
  simp [h.member, lastLeaf]

theorem Filled.entry (h : Filled f a q) : q (lastLeaf f a) = none :=
  (h.member _).mpr (Or.inl rfl)

theorem Filled.other (h : Filled f a q) (i : B) (r : Fin n) (ne : r ≠ terminal a) :
    q (Sum.inl (i,r)) ≠ none := by
  simp [h.member, initial, lastLeaf, ne]

theorem special_move (fill : Filled f a q) (σ : Equiv.Perm (Option B)) :
    ∃ x ∈ moved initial q σ, complete initial x = none := by
  by_cases h : σ none = none
  · exact ⟨some (Sum.inr a), moved_some.mpr
      (show none ≠ σ (q (Sum.inr a)) from fun e => fill.exit (σ.injective (e.symm.trans h.symm))), rfl⟩
  · exact ⟨none, moved_iff.mpr (Ne.symm h), rfl⟩

theorem final_move (fill : Filled f a q) (σ : Equiv.Perm (Option B)) :
    ∃ x ∈ moved initial q σ, complete initial x = some (f (terminal a)) := by
  by_cases h : σ none = some (f (terminal a))
  · have ne : before a ≠ terminal a := by
      intro eq
      have := congrArg Fin.val eq
      change a.val = n-1 at this
      omega
    refine ⟨some (Sum.inl (f (terminal a), before a)), moved_some.mpr ?_, rfl⟩
    change some (f (terminal a)) ≠ _
    exact fun e => fill.other _ _ ne (σ.injective (e.symm.trans h.symm))
  · exact ⟨some (lastLeaf f a), moved_some.mpr (by rw [fill.entry]; exact Ne.symm h), rfl⟩

theorem every_move (alt : Alternates f) (fill : Filled f a q) (σ : Equiv.Perm (Option B))
    (t : Fin n) :
    ∃ x ∈ moved initial q σ, complete initial x = some (f t) := by
  by_cases top : t = terminal a
  · rw [top]
    exact final_move fill σ
  have lt : t.val < n-1 := by
    by_contra! bad
    apply top
    apply Fin.ext
    change t.val = n-1
    omega
  let s := afterStep (n := n) ⟨t.val, lt⟩
  obtain ⟨x, _, lab, out⟩ := layer_move alt fill (s := t) (t := s) rfl σ
  exact ⟨some x, out, lab⟩

theorem touched_lower (alt : Alternates f) (fill : Filled f a q) (σ : Equiv.Perm (Option B)) :
    #(univ.image f) + 1 ≤ #(touched initial q σ) := by
  have sub : insert none ((univ.image f).image some) ⊆ touched initial q σ := by
    intro b hb
    rcases mem_insert.mp hb with rfl | h
    · exact mem_image.mpr (special_move fill σ)
    obtain ⟨i, ih, rfl⟩ := mem_image.mp h
    obtain ⟨t, _, rfl⟩ := mem_image.mp ih
    exact mem_image.mpr (every_move alt fill σ t)
  have := card_le_card sub
  rwa [card_insert_of_notMem (by simp), card_image_of_injective _ (Option.some_injective _)] at this

end BalancedExchange
