module

public import SparseColours.PeelDefs

/-! Unavoidable equalities and branching alternatives of a colour class. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V]
variable (q : ℕ) [NeZero q]

def tied (x : Multiset (Pair V)) (u v : V) : Prop :=
  ∀ c : V → Fin q, cost q x c = opt q x → c u = c v

def branch (x : Multiset (Pair V)) (u a b : V) : Prop :=
  ∀ c : V → Fin q, cost q x c = opt q x → c u = c a ∨ c u = c b

/-- A feasible colouring of the graph off u, with all neighbours of u identified. -/
def quotientOK (r : ℕ) (x : Multiset (Pair V)) (u : V) : Prop :=
  ∃ (c : V → Fin q) (a : Fin q), cost q (dropAt x u) c ≤ r ∧
     ∀ e ∈ x, incident u e = true → c (other u e) = a

end

end SparseColours
