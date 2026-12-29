module

public import Pendant.Failure
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Pendant

variable {V : Type} [Fintype V]

/-- The squared difference of the lengths of paired fibers costs at most the squared changes across the pairing. See `lem:fiber`. -/
theorem fiber {V : Type} [Fintype V] (f g : V → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i, f i ^ 2 = a^2) (hg : ∑ i, g i ^ 2 = b^2) :
    (a-b)^2 ≤ ∑ i, (f i - g i)^2 := by
  have h : ∑ i, f i * g i ≤ a*b := by
    by_contra! h
    have hu : 0 ≤ a*b := by positivity
    have hq := sum_mul_sq_le_sq_mul_sq univ f g
    rw [hf,hg,← mul_pow] at hq
    nlinarith only [h,hq,hu]
  have hi : ∑ i, (f i-g i)^2 = (∑ i, f i^2) + (∑ i, g i^2) - 2*(∑ i, f i*g i) := by
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hi,hf,hg]
  linarith only [h]

end Pendant
