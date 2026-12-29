module

public import SparseColours.StatisticDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours

variable {V : Type} [Fintype V] (q : ℕ) [NeZero q] (r : ℕ)

/-- Starting with a feasible state, stop just before the first draw exceeding
the budget, or return the final state when every draw is feasible. -/
def lastSuccess : {L : ℕ} → Multiset (Pair V) → (Fin L → Pair V) → Multiset (Pair V)
  | 0, x, _ => x
  | _+1, x, ω => if opt q (ω 0 ::ₘ x) ≤ r then
      lastSuccess (ω 0 ::ₘ x) (Fin.tail ω) else x

end SparseColours
