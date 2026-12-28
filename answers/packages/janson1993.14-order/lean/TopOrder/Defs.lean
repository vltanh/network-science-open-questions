module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TopOrder

/-- A fractional expression for the last-step loss. -/
def loss (a b c u t : ℝ) : ℝ := (2+5*u)*t / (a+(b+c*u)*t)

/-- Numerators of the unrestricted coefficients into column i. -/
def middle (k i : ℝ) : ℝ := 2*((i-1)*(k+2*i+1)+i*(k+2*i-1))

def far (k i : ℝ) : ℝ := (k+2*i-3)*(k+2*i+1)

/-- Ratio immediately before the last column. -/
def near (k : ℝ) : ℝ := 3*k*(k-1)/(2*(3*k-1))

/-- Oriented determinant at columns i and j. -/
def gap (h e : ℕ → ℝ) (i j : ℕ) : ℝ := h i*e j-e i*h j

/-- Positive column indices through twice the excess. -/
def row (r : ℕ) := Icc 1 (2*r)

/-- A finite weighted row transform. -/
def act (s : Finset ℕ) (a : ℕ → ℕ → ℝ) (h : ℕ → ℝ) (i : ℕ) :=
  ∑ v ∈ s, a i v*h v

/-- Nonnegative minors in the indicated source and target sets. -/
def minors (s t : Finset ℕ) (a : ℕ → ℕ → ℝ) : Prop :=
  ∀ i ∈ t, ∀ j ∈ t, i < j → ∀ v ∈ s, ∀ w ∈ s, v < w → 0 ≤ gap (a i) (a j) v w

/-- Ordered ratios in one row, in cross-multiplied form. -/
def ordered (s : Finset ℕ) (h e : ℕ → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i < j → 0 ≤ gap h e i j

end TopOrder
-- END SHARED DEFINITIONS
