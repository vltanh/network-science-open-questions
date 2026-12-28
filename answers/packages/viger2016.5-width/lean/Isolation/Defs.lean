module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Isolation

def slots {V : Type} [Fintype V] (d : V → ℝ) := ∑ i, (2 - d i)

def excess {V : Type} [Fintype V] (d : V → ℝ) := ∑ i, max (d i - 2) 0

def leaves {V : Type} [Fintype V] (d : V → ℝ) :=
  ∑ i, if d i = 1 then (1 : ℝ) else 0

end Isolation
-- END SHARED DEFINITIONS
