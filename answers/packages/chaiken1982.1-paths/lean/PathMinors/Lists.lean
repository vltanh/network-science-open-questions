module

public import PathMinors.Defs

@[expose] public section
open Finset Equiv
open scoped Classical
noncomputable section

namespace PathMinors

variable {V R : Type} [CommRing R] [Fintype V]

@[simp]
theorem mem_words (i j : V) (l : List V) :
    l ∈ words i j ↔ l.Nodup ∧ finish i l = j := by
  simp [words]

@[simp]
theorem mem_simple (i j : V) (l : List V) :
    l ∈ simple i j ↔ (i :: l).Nodup ∧ finish i l = j := by
  simp [simple, and_comm, and_left_comm, and_assoc]

theorem mem_cons (i j k : V) (l : List V) :
    k :: l ∈ words i j ↔ l ∈ simple k j := by
  rw [mem_words, mem_simple, finish]

omit [Fintype V] in
theorem finish_mem (i : V) (l : List V) : finish i l ∈ i :: l := by
  induction l generalizing i with
  | nil => simp [finish]
  | cons k l ih => exact List.mem_cons_of_mem i (ih k)

theorem simple_self (i : V) : simple i i = {[]} := by
  ext l
  cases l with
  | nil => simp [finish]
  | cons k l =>
    rw [mem_simple, List.nodup_cons, finish]
    simp only [mem_singleton, reduceCtorEq, iff_false]
    rintro ⟨⟨h, _⟩, e⟩
    exact h (e ▸ finish_mem k l)

theorem diagonal (A : Matrix V V R) (i : V) : paths A i i = 1 := by
  simp [paths, simple_self, cost]

/-- Decompose a terminal list at its first vertex. See `lem:split`. -/
theorem split (i j : V) (F : List V → R) :
    (∑ l ∈ words i j, F l) =
      (if i = j then F [] else 0) + ∑ k, ∑ l ∈ simple k j, F (k :: l) := by
  have ne : (∑ l ∈ (words i j).erase [], F l) = ∑ k, ∑ l ∈ simple k j, F (k :: l) := by
    symm
    rw [sum_sigma']
    apply sum_bij (fun p _ => p.1 :: p.2)
    · rintro ⟨k, l⟩ h
      exact mem_erase.mpr ⟨by simp, (mem_cons i j k l).mpr (mem_sigma.mp h).2⟩
    · rintro ⟨k, l⟩ _ ⟨x, y⟩ _ e
      simp at e
      obtain ⟨rfl, rfl⟩ := e
      rfl
    · intro l hl
      obtain ⟨h, e⟩ := mem_erase.mp hl
      cases l with
      | nil => exact (h rfl).elim
      | cons k l => exact ⟨⟨k, l⟩, mem_sigma.mpr ⟨mem_univ _, (mem_cons i j k l).mp e⟩, rfl⟩
    · intro p _
      rfl
  rw [← ne]
  by_cases e : i = j
  · rw [ite_eq_left e, add_sum_erase _ _ (by simp [finish, e])]
  · rw [ite_eq_right e, zero_add, erase_eq_of_notMem (by simp [finish, e])]

theorem start (A : Matrix V V R) (i j : V) :
    paths A i j = (if i = j then 1 else 0) +
      ∑ k, ∑ l ∈ simple k j, if i ∉ k :: l then A i k * cost A k l else 0 := by
  rw [paths, Matrix.of_apply, simple, sum_filter, split]
  simp only [cost, List.not_mem_nil, not_false_eq_true, ite_true]

/-- Subtracting a marked first step leaves exactly the terminal rule. See `lem:cancel`. -/
theorem local_cancel (A : Matrix V V R) (D : V → V → Prop) (i j : V) :
    (∑ l ∈ tips D i j, signed A i l) =
      paths A i j - ∑ k, if D i k then A i k * paths A k j else 0 := by
  rw [tips, sum_filter, split, start, add_sub_assoc, ← sum_sub_distrib]
  congr 1
  · simp [rule, signed, cost]
  apply sum_congr rfl
  intro k _
  have hsum : (if D i k then A i k * paths A k j else 0) =
      ∑ l ∈ simple k j, if D i k then A i k * cost A k l else 0 := by
    by_cases a : D i k <;> simp [a, paths, mul_sum]
  rw [hsum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro l _
  by_cases h : D i k <;> by_cases e : i ∈ k :: l <;>
    simp only [rule, signed, cost, h, e, not_true_eq_false, not_false_eq_true,
      iff_true, iff_false, ite_true, ite_false, sub_zero, zero_sub, sub_self]

end PathMinors
