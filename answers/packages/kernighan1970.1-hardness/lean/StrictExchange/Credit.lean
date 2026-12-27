module

public import StrictExchange.Split
public import Mathlib.Data.Fintype.Fin

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace StrictExchange

open Sum
variable {V : Type} [Fintype V] {k h : ℕ}
namespace Design
variable (R : Design V k h) {y : Plan V k} {S : Finset V}

def going (y : Plan V k) (u : Player V k) : Prop :=
  R.eligible u ∧ y (inl u) = advance k u.1

def bad (y : Plan V k) (u : Player V k) : Prop := y (inl u) ≠ u.1 ∧ ¬ R.going y u

def errors (y : Plan V k) : ℤ := ∑ u, bit (R.bad y u)

theorem errors_nn (y : Plan V k) : 0 ≤ R.errors y := sum_nonneg fun _ _ => bit_nn _

theorem clean (e : R.errors y = 0) (u : Player V k) :
    y (inl u) = u.1 ∨ R.going y u := by
  by_cases stay : y (inl u) = u.1
  · exact Or.inl stay
  · exact Or.inr (by_contra fun h => bit_zero e u ⟨stay,h⟩)

theorem split_incidence (u : Player V k) (i : Fin k) (t : Index V) :
    bit (R.incidence u (i,t)) =
      bit (i = u.1) * bit (t.val < size V + 2) +
      bit (i = advance k u.1) * bit (t.val < R.border u) := by
  by_cases e : i = u.1
  · subst i
    simp [incidence, Ne.symm (advance_ne R.many u.1), bit]
  · simp [incidence, e, bit_and]

theorem interval_sum {m n : ℕ} (le : m ≤ n) :
    ∑ t : Fin n, bit (t.val < m) = (m : ℤ) := by
  rw [sum_bits, Fin.card_filter_val_lt, min_eq_right le]

theorem credit_formula (y : Plan V k) (u : Player V k) :
    R.credit y u =
      (size V + 2 : ℤ) * (bit (y (inl u) = u.1) - 1) +
      R.border u * bit (y (inl u) = advance k u.1) := by
  unfold credit
  rw [Fintype.sum_prod_type]
  simp only [R.split_incidence, add_mul, sum_add_distrib, mul_assoc]
  simp only [← sum_mul, ← mul_sum, bit_univ, interval_sum R.cap, interval_sum (R.border_le u)]
  simp [Ne.symm (advance_ne R.many u.1), bit, add_mul]

theorem credit_by_move (y : Plan V k) (u : Player V k) :
    R.credit y u = bit (R.going y u) * ((R.border u : ℤ) - (size V + 2 : ℤ))
      - bit (R.bad y u) * (size V + 2 : ℤ) := by
  rw [R.credit_formula]
  by_cases stay : y (inl u) = u.1
  · simp [bad, going, stay, Ne.symm (advance_ne R.many u.1), bit]
  by_cases go : y (inl u) = advance k u.1
  · by_cases ok : R.eligible u
    · simp [bad, going, bit, ok, go, advance_ne R.many u.1]
      ring
    · have zero : R.border u = 0 := Nat.eq_zero_of_not_pos (fun p => ok ((R.border_pos u).mp p))
      simp [bad, going, bit, ok, go, advance_ne R.many u.1, zero]
  · simp [bad, going, bit, stay, go]

end Design

end StrictExchange
end
