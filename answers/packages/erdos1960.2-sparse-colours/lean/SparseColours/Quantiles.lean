module

public import SparseColours.Fresh
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
open scoped Classical
noncomputable section

namespace SparseColours

variable (V : Type) [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)

/-- Probability of a first failure at or before step m in the uniform simple graph
process. If no failure occurs the crossing index is one past the last edge. -/
def failureProb (m : ℕ) : ℝ := avg fun ω : Fresh V ((Fintype.card V).choose 2) =>
  if total (feasible q r) 0 ω.val ≤ m then 1 else 0

/-- Left quantile of the first failure index for a probability strictly between 0 and 1. -/
def crossingQuantile (a : ℝ) := sInf {m : ℕ | a ≤ failureProb V q r m}

end SparseColours
