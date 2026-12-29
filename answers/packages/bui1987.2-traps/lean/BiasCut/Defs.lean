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
namespace BiasCut

def lexBest {I : Type} (c : I → ℤ) (p : I → ℕ) (i : I) :=
  ∀ j, c i < c j ∨ (c i = c j ∧ p i ≤ p j)

def score (x y e : ℤ) := x + y - 2*e

def net (p q k : ℤ) := p + q - k

def energy (c a : ℤ) := 5*c + 2*a^2

end BiasCut
-- END SHARED DEFINITIONS
