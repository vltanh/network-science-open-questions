module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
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
namespace PacketMix

/-- Reversal on each side of the cut b in the interval [i,j]. -/
def packet (i j b x : ℕ) : ℕ :=
  if x < i ∨ j < x then x else if x ≤ b then i + b - x else b + 1 + j - x

def rotate (i j x : ℕ) : ℕ :=
  if x < i ∨ j < x then x else if x = j then i else x + 1

def swap (i j x : ℕ) : ℕ :=
  if x = i then j else if x = j then i else x

def hell (x y : ℝ) : ℝ := (Real.sqrt x - Real.sqrt y) ^ 2

def cost (x y : ℝ) : ℝ := x * Real.log (x / y) - x + y

def js (x y : ℝ) : ℝ := (cost x ((x+y)/2) + cost y ((x+y)/2)) / 2

/-- The card separation and the initial length scale are in mean packet lengths. -/
def potential (r x : ℝ) : ℝ :=
  x + (1 - Real.exp (-x/2)) + r * (1 - Real.exp (-x/r))

def down (z : ℝ) : ℝ := max (-z) 0

end PacketMix
-- END SHARED DEFINITIONS
