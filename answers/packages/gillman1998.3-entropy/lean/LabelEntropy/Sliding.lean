module

public import LabelEntropy.Moments

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LabelEntropy

variable {V : Type}

private theorem triangular (n : ℕ) (c : ℕ → ℝ) :
    ∑ i ∈ range n, ((n : ℝ) - 1 - i) * c i =
      ∑ j ∈ range n, ∑ i ∈ range j, c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ← ih, ← sum_add_distrib, Nat.cast_succ,
      show (n : ℝ) + 1 - 1 - n = 0 by ring, zero_mul, add_zero]
    exact sum_congr rfl fun i _ ↦ by ring

/-- Bound a sliding sum variance by upper bounds on covariance partial sums. See `lem:moving`. -/
theorem moving (n : ℕ) (v k R : ℝ) (c : ℕ → ℝ)
    (hh : ∀ j < n, ∑ i ∈ range j, c i ≤ (k - 1 + 2 * R) * v) (hv : 0 ≤ v) :
    n * v + 2 * ∑ i ∈ range n, ((n : ℝ) - 1 - i) * c i ≤ n * (2 * k + 4 * R) * v := by
  rw [triangular]
  have h := sum_le_sum (s := range n) fun j hj ↦ hh j (mem_range.mp hj)
  simp only [sum_const, card_range, nsmul_eq_mul] at h
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hv]

end LabelEntropy
