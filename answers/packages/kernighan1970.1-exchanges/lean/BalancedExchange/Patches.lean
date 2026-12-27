module

public import BalancedExchange.Slots

@[expose] public section
open Finset
namespace BalancedExchange

variable {B : Type} [DecidableEq B] [Fintype B] {i j : B} {n : ℕ}

omit [Fintype B] in
theorem left_label (i j x : B) (t : Fin (n/2)) :
    striped i j (x, leftSlot t) = x := by
  have h : (leftSlot t).val % 2 ≠ 1 := by unfold leftSlot; simp
  simp [striped, switchRow, h]

omit [Fintype B] in
theorem right_label (i j : B) (t : Fin (n/2)) :
    striped i j (i, rightSlot t) = j := by
  have h : (rightSlot t).val % 2 = 1 := by unfold rightSlot; simp
  simp [striped, switchRow, h]

theorem stripes_patch (i j b : B) (t : Fin (n/2)) :
    #(patch i j t ∩ block (striped i j) b) = 1 := by
  have eq : patch i j t ∩ block (striped i j) b =
      {if b = j then (i, rightSlot t) else (b, leftSlot t)} := by
    ext ⟨x,r⟩
    simp only [mem_inter, mem_patch, in_block, mem_singleton]
    by_cases a : b = j
    · rw [ite_eq_left a, a]
      constructor
      · rintro ⟨(⟨ne, rfl⟩ | ⟨rfl, rfl⟩), lab⟩
        · exact (ne ((left_label ..).symm.trans lab)).elim
        · rfl
      · rintro h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact ⟨Or.inr ⟨rfl,rfl⟩, right_label ..⟩
    · rw [ite_eq_right a]
      constructor
      · rintro ⟨(⟨ne, rfl⟩ | ⟨rfl, rfl⟩), lab⟩
        · rw [left_label] at lab
          rw [lab]
        · exact (a (lab.symm.trans (right_label ..))).elim
      · rintro h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact ⟨Or.inl ⟨a,rfl⟩, left_label ..⟩
  rw [eq, card_singleton]

theorem rows_patch (ne : i ≠ j) (b : B) (t : Fin (n/2)) :
    #(patch i j t ∩ block row b) = if b = i then 2 else if b = j then 0 else 1 := by
  by_cases a : b = i
  · subst b
    have eq : patch i j t ∩ block row i = {(i, leftSlot t), (i, rightSlot t)} := by
      ext ⟨x,r⟩
      simp only [mem_inter, mem_patch, in_block, row, mem_insert, mem_singleton, Prod.mk.injEq]
      grind
    rw [eq, card_pair (by simp [different]), ite_eq_left rfl]
  by_cases h : b = j
  · subst b
    have eq : patch i j t ∩ block row j = ∅ := by
      ext ⟨x,r⟩
      simp only [mem_inter, mem_patch, in_block, row, notMem_empty]
      grind
    simp [eq, a]
  have eq : patch i j t ∩ block row b = {(b, leftSlot t)} := by
    ext ⟨x,r⟩
    simp only [mem_inter, mem_patch, in_block, row, mem_singleton, Prod.mk.injEq]
    grind
  simp [eq, a, h]

theorem patch_gap (ne : i ≠ j) (t : Fin (n/2)) :
    square row (patch i j t) - square (striped i j) (patch i j t) = 2 := by
  rw [square, square, ← sum_sub_distrib]
  simp only [rows_patch ne, stripes_patch]
  rw [← sum_subset (show ({i,j} : Finset B) ⊆ univ from subset_univ _) (by
    intro b _ h
    simp [show b ≠ i by grind, show b ≠ j by grind])]
  rw [sum_pair ne]
  norm_num [Ne.symm ne]

end BalancedExchange
