module

public import Equitable.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Equitable

variable {V : Type} [Fintype V]

/-- A degree floor converts a codegree bound to a Gram bound. See `lem:center`. -/
theorem centerBound (J : Type) [Fintype J] (x y : J → ℝ) (p b : ℝ)
    (hp : 0 ≤ p) (hx : p * Fintype.card J ≤ ∑ j, x j)
    (hy : p * Fintype.card J ≤ ∑ j, y j)
    (hc : dotRow x y ≤ p^2 * Fintype.card J + b) :
    dotRow (fun j => x j - p) (fun j => y j - p) ≤ b := by
  unfold dotRow at *
  have e (j : J) : (x j - p)*(y j - p) = x j*y j - p*x j - p*y j + p^2 := by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hx hp, mul_le_mul_of_nonneg_left hy hp]

/-- The energy of selected rows is a sum of row products. See `lem:energy`. -/
theorem energy (I J : Type) [Fintype J] (A : I → J → ℝ)
    (S : Finset I) (m b : ℝ) (hm : 0 ≤ m)
    (h : ∀ i j, dotRow (A i) (A j) ≤ b + if i = j then m else 0) :
    ∑ j, (col A S j)^2 ≤ S.card * m + (S.card : ℝ)^2 * b := by
  have he : ∑ j, (col A S j)^2 = ∑ i ∈ S, ∑ l ∈ S, dotRow (A i) (A l) := by
    simp only [col, sq, sum_mul, mul_sum, dotRow]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i hi
    rw [sum_comm]
    simp only [mul_comm]
  have hu (i : I) : (∑ j ∈ S, if i = j then m else 0) ≤ m := by
    rw [sum_ite_eq]
    split
    · exact le_rfl
    · exact hm
  rw [he]
  calc
    _ ≤ ∑ _i ∈ S, ((S.card : ℝ)*b + m) := by
      refine sum_le_sum fun i _ => ?_
      calc
        _ ≤ ∑ j ∈ S, (b + if i = j then m else 0) := sum_le_sum fun j _ => h i j
        _ ≤ _ := by
          simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
          exact add_le_add le_rfl (hu i)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

end Equitable
