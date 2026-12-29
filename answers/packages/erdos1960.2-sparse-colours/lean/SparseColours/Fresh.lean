module

public import SparseColours.Setup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours

/-- Uniform words of oriented pairs with no repeated unoriented edge. -/
abbrev Fresh (V : Type) [Fintype V] (L : ℕ) :=
  {ω : Fin L → Pair V // Function.Injective
    (fun i => ({(ω i).val.1, (ω i).val.2} : Finset V))}

end SparseColours
