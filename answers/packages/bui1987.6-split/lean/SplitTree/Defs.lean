module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace SplitTree

def incidence (l r a b : Bool) : Prop :=
  (l = true → a = true) ∧ (r = true → b = false)

def charge (a b : Bool) : ℕ := if a && !b then 1 else 0

def bit (a : Bool) : ℝ := if a then 1 else 0

def hd {V : Type} (I : Finset V) (A B : V → Bool) : ℝ :=
  ∑ i ∈ I, |bit (A i) - bit (B i)|

def threshold (x : ℝ) : Bool := decide (1 ≤ 2*x)

def parity (m : ℕ) : ℤ := (-1)^m

end SplitTree
-- END SHARED DEFINITIONS
