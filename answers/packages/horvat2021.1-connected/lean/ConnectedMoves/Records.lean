module

public import ConnectedMoves.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ConnectedMoves

/-- Cancellation across an oriented matching, `lem:cancel`. -/
theorem cancel {I : Type} [Fintype I] (a b : I → ℕ) (p : I ≃ I) (u : I)
    (h : ∀ i, i ≠ u → a i = b i) (hp : ∀ i, a i = b (p i)) :
    a u = b u := by
  have hall : ∑ i, a i = ∑ i, b i := by
    simp_rw [hp]
    exact p.sum_comp b
  have hrest : ∑ i ∈ univ.erase u, a i = ∑ i ∈ univ.erase u, b i :=
    sum_congr rfl fun i hi => h i (mem_erase.mp hi).1
  rw [← sum_erase_add _ a (mem_univ u), ← sum_erase_add _ b (mem_univ u), hrest] at hall
  exact Nat.add_left_cancel hall

private theorem skipBlock (m : ℕ) (l t : List ℕ) (h : ∀ i ∈ l, i ≤ m) :
    records m (l ++ t) = records m t := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx := h x (by simp)
    rw [List.cons_append, records, ite_eq_right (not_lt.mpr hx)]
    exact ih fun i hi => h i (by simp [hi])

/-- Decoding the component entries, `lem:recover`. -/
theorem recover (m : ℕ) (xs : List (ℕ × List ℕ)) (h : segments m xs) :
    records m (xs.flatMap (fun z => z.1 :: z.2)) = xs.map Prod.fst := by
  induction xs generalizing m with
  | nil => rfl
  | cons z zs ih =>
    rcases z with ⟨a,t⟩
    rw [segments] at h
    simp only [List.flatMap_cons, List.cons_append, List.map_cons]
    rw [records, ite_eq_left h.1, skipBlock _ _ _ h.2.1, ih a h.2.2]

private theorem tri {U : Type} [DecidableEq U] (a b c : Finset U) :
    (a \ c).card ≤ (a \ b).card + (b \ c).card := by
  apply le_trans _ (card_union_le (a \ b) (b \ c))
  apply card_le_card
  intro x hx
  obtain ⟨ha,hc⟩ := mem_sdiff.mp hx
  by_cases hb : x ∈ b
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,hc⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hb⟩)

private theorem shared {U : Type} [DecidableEq U] (a b : Finset U) (x : U) :
    (insert x a \ insert x b).card ≤ (a \ b).card := by
  apply card_le_card
  intro y hy
  simp only [mem_sdiff, mem_insert] at *
  tauto

private theorem oneInsert {V : Type} (x y : V) (l : List V) :
    (arrows x (y::l) \ arrows x l).card ≤ 2 ∧
    (arrows x l \ arrows x (y::l)).card ≤ 1 := by
  cases l with
  | nil => simp [arrows]
  | cons z l =>
    have h : arrows x (y::z::l) \ arrows x (z::l) ⊆ {(x,y),(y,z)} := by
      intro a ha
      simp only [arrows, mem_sdiff, mem_insert, mem_singleton] at *
      tauto
    have h' : arrows x (z::l) \ arrows x (y::z::l) ⊆ {(x,z)} := by
      intro a ha
      simp only [arrows, mem_sdiff, mem_insert, mem_singleton] at *
      tauto
    exact ⟨(card_le_card h).trans ((card_insert_le _ _).trans (by simp)),
      (card_le_card h').trans (by simp)⟩

private theorem deletion {V : Type} (x : V) {w u : List V} (h : w.Sublist u) :
    (arrows x u \ arrows x w).card ≤ 2 * (u.length - w.length) ∧
    (arrows x w \ arrows x u).card ≤ u.length - w.length := by
  induction h generalizing x with
  | slnil => simp
  | @cons w u y h ih =>
    have hh := ih x
    have hi := oneInsert x y u
    have hf := tri (arrows x (y::u)) (arrows x u) (arrows x w)
    have hb := tri (arrows x w) (arrows x u) (arrows x (y::u))
    have hl := h.length_le
    simp only [List.length_cons]
    omega
  | @cons_cons w u y h ih =>
    rw [arrows, arrows, List.length_cons, List.length_cons, Nat.add_sub_add_right]
    exact ⟨(shared _ _ _).trans (ih y).1, (shared _ _ _).trans (ih y).2⟩

/-- Change of links through a common subword, `lem:splice`. -/
theorem splice {V : Type} (x : V) (w u v : List V)
    (hu : w.Sublist u) (hv : w.Sublist v) :
    (arrows x u \ arrows x v).card ≤
      2 * (u.length - w.length) + (v.length - w.length) := by
  exact (tri _ (arrows x w) _).trans
    (Nat.add_le_add (deletion x hu).1 (deletion x hv).2)

end ConnectedMoves
