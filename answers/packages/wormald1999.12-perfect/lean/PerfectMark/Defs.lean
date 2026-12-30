module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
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
namespace PerfectMark

def profile (x : ℝ) :=
  1 + Real.exp (-x)^2 + 2*Real.exp (-x)*Real.cos x - 4*Real.exp (-x)

def flow (a s : ℝ) := a * Real.exp (-s)/(1-a+a*Real.exp (-s))

def mass (m : ℝ) (k : ℕ) := Real.exp (-m) * m^k / k.factorial

def shift (r : ℝ) (i : ℕ) :=
  -(r*(r+1)/2 + r*(r-1)/2 * (-1 : ℝ)^i)/r^i

end PerfectMark
-- END SHARED DEFINITIONS
