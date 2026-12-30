module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open Filter
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace CliquePacking

/-- Available pair budget when the terminal count is q. -/
def budget (q : ℝ) : ℝ := q*(2*q-1)

end CliquePacking
-- END SHARED DEFINITIONS
