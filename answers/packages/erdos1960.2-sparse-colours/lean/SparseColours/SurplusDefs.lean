module

public import SparseColours.Setup

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours

/-- The occurrences with both endpoints in a specified set of vertices. -/
def insideSet {V : Type} [Fintype V] (S : Finset V) (x : Multiset (Pair V)) :=
  x.filter (fun e => e.val.1 ∈ S ∧ e.val.2 ∈ S)

end SparseColours
