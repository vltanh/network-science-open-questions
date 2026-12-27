module

public import SparseColours.Setup

/-! Finite tests for deleting vertices of small degree. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V]

def star (x : Multiset (Pair V)) (v : V) : Multiset (Pair V) :=
  x.filter (fun e => incident v e = true)

def dropAt (x : Multiset (Pair V)) (v : V) : Multiset (Pair V) :=
  x.filter (fun e => incident v e ≠ true)

def other (v : V) (e : Pair V) : V := if v = e.val.1 then e.val.2 else e.val.1

def prune : List V → Multiset (Pair V) → Multiset (Pair V)
  | [], x => x
  | v :: vs, x => prune vs (dropAt x v)

/-- A deletion order that can be reversed greedily with q colours. -/
def peelable (q : ℕ) : List V → Multiset (Pair V) → Prop
  | [], _ => True
  | v :: vs, x => (star x v).card < q ∧ peelable q vs (dropAt x v)

end

end SparseColours
