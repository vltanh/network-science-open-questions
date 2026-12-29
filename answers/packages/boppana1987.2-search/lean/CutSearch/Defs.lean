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
namespace CutSearch

def estimate {I : Type} (Q : I → ℝ) (d r : I → I → ℝ) (t : ℝ) (x y : I) :=
  Q y - r x y + 4*t*d x y

def nearSet {I : Type} (V : Finset I) (Q : I → ℝ) (d : I → I → ℝ)
    (s : I) (t : ℝ) :=
  V.filter fun u => Q s - Q u ≤ 16*t*d s u

def farther {I : Type} (d : I → I → ℝ) (s x y : I) :=
  if d s x ≤ d s y then y else x

def signal (n a c : ℝ) := n*(a-c)^2/2

end CutSearch
-- END SHARED DEFINITIONS
