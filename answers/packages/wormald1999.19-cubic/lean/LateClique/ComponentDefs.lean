module

public import LateClique.Process

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

-- BEGIN COMPONENT LAW DEFINITIONS
namespace LateClique

/-- The even exterior volumes for the fixed degree. -/
def evenOrders (d : ℕ) : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {m | Even (d*m)}

def leftSide (k m : ℕ) : Finset (Fin k ⊕ Fin m) :=
  univ.image Sum.inl

def costScale (d n : ℕ) : ℝ := n * (Real.log n)^(d-1)

end LateClique
-- END COMPONENT LAW DEFINITIONS
