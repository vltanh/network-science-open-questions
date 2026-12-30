module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset Filter PowerSeries
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ClusterLaw

/-- The formal Euler derivative. -/
def euler (f : ℝ⟦X⟧) : ℝ⟦X⟧ := X * derivative f

/-- Equation (10) of Callaway et al. with parameter twice the edge probability. -/
def equation (a : ℝ) (f : ℝ⟦X⟧) : Prop :=
  f + C a * euler f = X + C a * euler f * f

/-- Probability of a birth at total k and height j. -/
def birth (a : ℝ) (k j : ℕ) : ℝ := j / ((j:ℝ) + a*k)

/-- Probability of a loss at total k and positive height j. -/
def loss (a : ℝ) (k j : ℕ) : ℝ := a*k / ((j:ℝ) + a*k)

/-- Starting just after a birth, lose height down to j and then give birth. -/
def step (a : ℝ) (k i j : ℕ) : ℝ :=
  if 0 < j ∧ j ≤ i+1 then birth a k j * ∏ r ∈ Ico j (i+1), loss a k (r+1) else 0

/-- The transfer matrix at population k. -/
def matrix (a : ℝ) (n k : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  fun i j => step a k i j

/-- Chronological product through population k with room for heights up to n+1. -/
def transfer (a : ℝ) (n k : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  ((List.range k).map fun r => matrix a n (r+1)).prod

/-- Closed formula for the probability of a size k component at a uniform vertex. -/
def weight (a : ℝ) (k : ℕ) : ℝ := transfer a k k 0 1

/-- Generating function for finite components at a uniform vertex. -/
def law (a : ℝ) (z : ℂ) : ℂ := ∑' k, (weight a k : ℂ) * z^k

/-- Probability outside sizes one through n. -/
def tail (a : ℝ) (n : ℕ) : ℝ := 1 - ∑ k ∈ range (n+1), weight a k

end ClusterLaw
-- END SHARED DEFINITIONS
