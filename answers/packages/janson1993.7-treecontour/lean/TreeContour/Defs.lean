module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TreeContour

def pairs (m : ℕ) :=
  (Nat.factorial (2*m) : ℝ) / (2^m * Nat.factorial m)

def weight (n m j l : ℕ) (d : ℝ) :=
  d * Nat.factorial n * pairs l / (Nat.factorial j * pairs m)

def dilate (j l : ℕ) (c : ℝ) :=
  (c*j/(2*l))^(2*l)

def height (j : ℕ) :=
  Real.exp (-(j:ℝ)) * (j:ℝ)^j / Nat.factorial j

def entropy (c x : ℝ) :=
  x * (1 + Real.log c) + (c-2*x) * Real.log (1-x)
  - (1-x)*Real.log (1-x) - x - (c/2-x)*Real.log (1-2*x/c) - x

def phase (c x : ℝ) :=
  x - 1 - c/2 * Real.log x + (1-c/2) * Real.log (2-x)

def alpha (c : ℝ) := (3-c-2/c)/2

def beta (c : ℝ) (simple : Bool) :=
  (1+2/c)/2 + if simple then (1+c)*(1-c/2) else 0

def correction (c : ℝ) (simple : Bool) (a b y : ℝ) :=
  alpha c * ((y-a)^2 - b) + beta c simple * (y-a)

end TreeContour
-- END SHARED DEFINITIONS
