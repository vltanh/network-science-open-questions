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
namespace CoarseCut

def boundary (r p e : ℤ) : ℤ := 3*r + p - 2*e

def finish (E j h : ℤ) : ℤ := E + j - 2*h

def expected (E j n : ℝ) := E + j*(n-E)/(n+j)

def gain (x : ℤ) := 2*x - 3

def pairGain (x y e : ℤ) := gain x + gain y - 2*e

def cost (a h : ℤ) := 5*h + 4*a^2

end CoarseCut
-- END SHARED DEFINITIONS
