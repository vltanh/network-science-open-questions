module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TerminalFlow

def residual {E : Type} (C : Finset E) (f : E → ℤ) : ℤ :=
  ∑ e ∈ C, (1 - f e)

def openArcs {E : Type} (C : Finset E) (f : E → ℤ) :=
  C.filter fun e => f e < 1

def decisions (r : ℕ) (votes : Finset ℕ) : Prop :=
  r ≤ votes.card

end TerminalFlow
-- END SHARED DEFINITIONS
