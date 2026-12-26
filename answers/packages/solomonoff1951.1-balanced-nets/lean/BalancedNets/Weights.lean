module

public import BalancedNets.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Product laws for rows and the probability that all destinations lie in a set. -/

@[expose] public section

namespace BalancedNets

open Finset

@[simp] lemma bit_of_true {P : Prop} (h : P) : bit P = 1 := ite_eq_left h
@[simp] lemma bit_of_false {P : Prop} (h : ¬ P) : bit P = 0 := ite_eq_right h

lemma bit_and (P Q : Prop) : bit (P ∧ Q) = bit P * bit Q := by
  by_cases h : P <;> simp [h]

lemma bit_nonneg (P : Prop) : 0 ≤ bit P := by
  by_cases h : P <;> simp [h]

lemma bit_mono {P Q : Prop} (h : P → Q) : bit P ≤ bit Q := by
  by_cases hp : P
  · rw [bit_of_true hp, bit_of_true (h hp)]
  · rw [bit_of_false hp]
    exact bit_nonneg _

variable {V : Type*} [Fintype V] [DecidableEq V] (p : Draw V)

lemma row_nonneg (d : ℕ) (A : Finset V) : 0 ≤ row p d A := by
  induction d generalizing A with
  | zero => rw [row]; split <;> simp
  | succ d ih =>
    rw [row]
    refine sum_nonneg fun B _ => sum_nonneg fun C _ => ?_
    split
    · exact mul_nonneg (p.nonneg B) (ih C)
    · exact le_rfl

omit [DecidableEq V] in
lemma cap_nonneg (U : Finset V) : 0 ≤ cap p U :=
  sum_nonneg fun A _ => mul_nonneg (p.nonneg A) (bit_nonneg _)

omit [DecidableEq V] in
lemma cap_mono : Monotone (cap p) := by
  intro U W h
  exact sum_le_sum fun A _ => mul_le_mul_of_nonneg_left
    (bit_mono fun h' => Subset.trans h' h) (p.nonneg A)

omit [DecidableEq V] in
@[simp] lemma cap_univ : cap p univ = 1 := by
  simp [cap, p.total]

omit [DecidableEq V] in
lemma cap_pos (hp : p.Full) (U : Finset V) (hu : U.Nonempty) : 0 < cap p U := by
  obtain ⟨x, hx⟩ := hu
  apply lt_of_lt_of_le _ (single_le_sum (f := fun A => p.weight A * bit (A ⊆ U))
    (fun A _ => mul_nonneg (p.nonneg A) (bit_nonneg _)) (mem_univ {x}))
  simpa [hx] using hp x

omit [DecidableEq V] in
lemma cap_lt (hp : p.Full) (U : Finset V) {x : V} (hx : x ∉ U) : cap p U < 1 := by
  rw [← cap_univ p]
  apply sum_lt_sum (fun A _ => mul_le_mul_of_nonneg_left
    (bit_mono fun _ => subset_univ A) (p.nonneg A))
  exact ⟨{x}, mem_univ _, by simpa [hx] using hp x⟩

lemma row_eval (d : ℕ) (f : Finset V → ℝ) :
    ∑ A, row p (d + 1) A * f A =
      ∑ B, ∑ C, p.weight B * row p d C * f (B ∪ C) := by
  simp only [row, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro B _
  rw [sum_comm]
  simp

/-- Independent draws avoid the complement of a set with a power probability. -/
lemma row_cap (d : ℕ) (U : Finset V) :
    ∑ A, row p d A * bit (A ⊆ U) = cap p U ^ d := by
  induction d with
  | zero => simp [row]
  | succ d ih =>
    rw [row_eval, pow_succ', ← ih]
    conv => rhs; lhs; unfold cap
    rw [sum_mul_sum]
    apply sum_congr rfl
    intro B _
    apply sum_congr rfl
    intro C _
    rw [union_subset_iff, bit_and]
    ring

lemma row_sum (d : ℕ) : ∑ A, row p d A = 1 := by
  simpa using row_cap p d univ

lemma mass_nonneg (d : V → ℕ) (g : Net V) : 0 ≤ mass p d g :=
  prod_nonneg fun x _ => row_nonneg p (d x) (g x)

/-- The independent row model has total weight one. -/
theorem mass_sum (d : V → ℕ) : ∑ g, mass p d g = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun x A => row p (d x) A)]
  simp [row_sum]

/-- Probability that every row of the net lies in its prescribed set. -/
lemma mass_boxes (d : V → ℕ) (U : V → Finset V) :
    (∑ g, mass p d g * bit (∀ x, g x ⊆ U x)) = ∏ x, cap p (U x) ^ d x := by
  have h (g : Net V) : bit (∀ x, g x ⊆ U x) = ∏ x, bit (g x ⊆ U x) := by
    by_cases hg : ∀ x, g x ⊆ U x
    · rw [bit_of_true hg]
      exact (prod_eq_one fun x _ => bit_of_true (hg x)).symm
    · rw [bit_of_false hg]
      obtain ⟨x, hx⟩ := not_forall.mp hg
      exact (prod_eq_zero (mem_univ x) (bit_of_false hx)).symm
  simp only [mass, h, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun x A => row p (d x) A * bit (A ⊆ U x))]
  simp only [row_cap]

lemma mass_inside (d : V → ℕ) (U : Finset V) :
    (∑ g, mass p d g * bit (∀ x, g x ⊆ U)) = cap p U ^ ∑ x, d x := by
  rw [mass_boxes p d (fun _ => U), prod_pow_eq_pow_sum]

end BalancedNets
