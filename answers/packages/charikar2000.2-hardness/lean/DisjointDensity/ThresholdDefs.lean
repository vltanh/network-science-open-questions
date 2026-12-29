module

public import DisjointDensity.LiftDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

variable {V : Type}

def padCompl (F : Arc V) : Arc (V × Bool) := fun p q =>
  p ≠ q ∧ ¬ (p.2 = false ∧ q.2 = false ∧ F p.1 q.1)

def AtLeast (G : Arc V) (p q : ℕ) : Prop :=
  ∃ S T : Finset V, S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
    p^2 * #S * #T ≤ q^2 * (edges G S T)^2

end DisjointDensity
