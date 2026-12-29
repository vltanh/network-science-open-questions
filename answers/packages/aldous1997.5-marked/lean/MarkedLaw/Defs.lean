module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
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
namespace MarkedLaw

def F (t s : ℝ) := ((s-t)^3+t^3)/6

def logWeight (t l s w : ℝ) := -t*l + w - F t s

def ratio (r : ℝ) := (6*r+1)*(6*r+5)/(24*(r+1))

def index (r : ℝ) := 3*r + 1/2

def coefficient : ℕ → ℝ
  | 0 => 1
  | n+1 => ratio n * coefficient n

def flux (R : ℕ) (A : ℝ → ℝ) :=
  3*(R:ℝ) * coefficient R * A (index R + 1)

def target (m : ℕ) :=
  Real.sqrt (2/3) * (5/18)^m / (Nat.factorial (2*m) : ℝ)

end MarkedLaw
-- END SHARED DEFINITIONS
