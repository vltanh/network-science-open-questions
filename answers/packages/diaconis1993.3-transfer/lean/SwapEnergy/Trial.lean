module

public import SwapEnergy.Transfer

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SwapEnergy

variable {V : Type}

/-- Variational bound for a matching trial certificate. See `thm:trial`. -/
theorem matching {V : Type} [Fintype V] (A : V → V → ℝ) (u j : V → ℝ)
    (m d t : ℝ) (hd : 1 ≤ d) (ht : 0 ≤ t) (h : Trial A u j m d t) :
    m * (1+t)^2 ≤ (1+(2*d-1)*t^2) * (∑ x, ∑ y, A x y * (u x + u y)^2) := by
  let a := ∑ x, ∑ y, A x y * u x ^ 2
  have mark : (∑ y, j y * u y ^ 2) = t^2 * a := by
    simp only [h.mark]
    rw [sum_comm]
    simp only [a, mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have free : m ≤ (1+(2*d-1)*t^2) * a := by
    have e : (∑ x, (m * u x^2 - (2*d-1)*(j x * u x^2))) ≤ a := by
      apply sum_le_sum
      intro x _
      rw [← mul_assoc, ← sub_mul, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (h.free x) (sq_nonneg _)
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h.unit, mark] at e
    linarith only [e]
  have gain : (1+t)^2 * a ≤ ∑ x, ∑ y, A x y * (u x + u y)^2 := by
    simp only [a, mul_sum]
    apply sum_le_sum
    intro x _
    apply sum_le_sum
    intro y _
    rcases (h.nn x y).eq_or_lt with he|he
    · rw [← he]
      simp
    rw [mul_left_comm, ← mul_pow, add_mul, one_mul]
    apply mul_le_mul_of_nonneg_left _ he.le
    exact pow_le_pow_left₀ (add_nonneg (h.pos x) (mul_nonneg ht (h.pos x)))
      (add_le_add le_rfl (h.extend x y he)) _
  have hp : 0 ≤ 1+(2*d-1)*t^2 :=
    add_nonneg zero_le_one (mul_nonneg (by linarith) (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left free (sq_nonneg (1+t)),
    mul_le_mul_of_nonneg_left gain hp]

end SwapEnergy
