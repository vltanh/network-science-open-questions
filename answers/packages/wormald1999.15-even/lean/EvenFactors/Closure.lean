module

public import EvenFactors.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EvenFactors

variable {V : Type}

/-- Evaluate the recurrence for inserting units of even size. See `lem:completion`. -/
theorem completion (u : ℝ) (B : ℕ → ℝ) (t s : ℕ)
    (h : ∀ i, B (i+1) = insertion u (t+i) * B i) :
    B s = B 0 * ∏ i ∈ range s, insertion u (t+i) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [h s, prod_range_succ, ih]
    ring

end EvenFactors
