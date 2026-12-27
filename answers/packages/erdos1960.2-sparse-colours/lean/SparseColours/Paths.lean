module

public import SparseColours.WindowDefs

/-! Descending active counts with a rising-factorial weight at each recorded rank. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

/-- Number of factors from the marked ranks in a list of steps. -/
def degreeSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, k) :: steps => degreeSum steps + k

/-- The active population a decreases by at least one at every deletion. -/
def allowed : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | h, (a, _) :: steps => 0 < a ∧ a ≤ h ∧ allowed (a-1) steps

/-- At state h with a active, the latest active rank in a uniform ordering is
m + 1 with probability (m choose (a-1)) / (h choose a). There remain m items.
The second entry of the step sets the degree of the rising factorial here.
Its starting point is shifted by the sum of degrees on later steps. -/
def chainMoment : ℕ → List (ℕ × ℕ) → ℝ
  | _, [] => 1
  | h, (a, k) :: steps =>
    ∑ m ∈ Finset.range h, (m.choose (a-1) : ℝ) / (h.choose a : ℝ) *
        ((m+1+degreeSum steps).ascFactorial k : ℝ) * chainMoment m steps

/-- Product of the active fractions with denominator shifted by the unused degree. -/
def chainProduct : List (ℕ × ℕ) → ℝ
  | [] => 1
  | (a, k) :: steps =>
    ((a : ℝ) / ((a : ℝ) + (degreeSum steps + k : ℕ))) * chainProduct steps

end

end SparseColours
