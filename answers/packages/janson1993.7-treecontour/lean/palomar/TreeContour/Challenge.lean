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

open TreeContour
open scoped Classical

namespace TreeContourChallenge

theorem scale (j l : ℕ) (c : ℝ) (hc : 0 < c) :
    dilate j l c * (2 * (l : ℝ)/c)^(2*l) = (j : ℝ)^(2*l) := by sorry

theorem coefficient (n m j l : ℕ) (d c : ℝ) (hc : 0 < c) :
    pairs m / Nat.factorial n * weight n m j l d *
      (dilate j l c * (2 * (l : ℝ)/c)^(2*l) / Nat.factorial (2*l)) =
      d * (j : ℝ)^(2*l) / (2^l * Nat.factorial l * Nat.factorial j) := by sorry

theorem height_pos (j : ℕ) : 0 < height j := by sorry

theorem decrease (j : ℕ) : height (j+1) < height j := by sorry

theorem peak (m l : ℕ) (h : l ≤ m) : 0 < height (2*m) / height (2*l) ∧
    height (2*m) / height (2*l) ≤ 1 := by sorry

theorem slope (c x : ℝ) (hc : 0 < c) (hx : x < 1) (hy : 2*x < c) :
    HasDerivAt (entropy c)
      (1 + Real.log ((c-2*x)/(1-x)) - (c-2*x)/(1-x)) x := by sorry

theorem decay (c x : ℝ) (hc : 0 < c) (hx : x < 1) (hy : 2*x < c) :
    deriv (entropy c) x ≤ 0 ∧
      ((c-2*x) ≠ 1-x → deriv (entropy c) x < 0) := by sorry

theorem linearTerm (c k : ℝ) :
    (2-c/2)*k^2 - (1+2/c)*(k*(k-1)/2) = alpha c*k^2 + beta c false*k := by sorry

theorem simplicity (c k : ℝ) :
    beta c false*k + (-1/2-c/2)*(c-2)*k = beta c true*k := by sorry

theorem nonzero (c : ℝ) (simple : Bool) (hc : 1 < c) :
    alpha c ≠ 0 ∨ beta c simple ≠ 0 := by sorry

theorem support (c : ℝ) (simple : Bool) (a b y u v : ℝ) (hc : 1 < c)
    (hu : y ≠ u) (hv : y ≠ v) (huv : u ≠ v) :
    correction c simple a b y ≠ 0 ∨ correction c simple a b u ≠ 0 ∨
      correction c simple a b v ≠ 0 := by sorry

theorem phaseSlope (c x : ℝ) (hx : 0 < x) (hy : x < 2) :
    HasDerivAt (phase c) (-(x-1)*(x-c)/(x*(2-x))) x := by sorry

theorem wrongSign (c x : ℝ) (hx : 1 < x) (hy : x < 2) :
    (x < c → 0 < deriv (phase c) x) ∧ (c < x → deriv (phase c) x < 0) := by sorry

end TreeContourChallenge
