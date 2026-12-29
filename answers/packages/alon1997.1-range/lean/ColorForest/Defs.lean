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
namespace ColorForest

def wrong {C : Type} [DecidableEq C] (actual report : C) (w : ℕ) :=
  if report = actual then 0 else w

def joined {V J C : Type} (fixed : V → Prop) [DecidablePred fixed]
    (child : V → J) (a : V → C) (choice : J → V → C) (u : V) :=
  if fixed u then a u else choice (child u) u

end ColorForest
-- END SHARED DEFINITIONS
