module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeMeans

variable {V : Type} [Fintype V]

/-- Trace power for a family of squared and scaled eigenvalues. -/
def moment (x : V → ℝ) (k : ℕ) := ∑ i, x i ^ k

/-- Number of entries reaching a threshold. -/
def above (x : V → ℝ) (a : ℝ) := ∑ i, if a ≤ x i then (1 : ℝ) else 0

/-- Shift a sequence of raw moments by subtracting a constant from the variable. -/
def centered (s : ℕ → ℝ) (b : ℝ) (k : ℕ) :=
  ∑ i ∈ range (k+1), s i * (-b)^(k-i) * (k.choose i : ℝ)

/-- Expectation in a finite measure. -/
def avg (p x : V → ℝ) := ∑ i, p i * x i

/-- Clip both tails at the same magnitude. -/
def clip (r x : ℝ) := max (-r) (min x r)

/-- Classical membership test for the exceptional outcomes. -/
def exceptional (p : V → ℝ) (G : Set V) := ∑ i, if i ∈ G then 0 else p i

/-- Restrict a function to the controlled outcomes, assigning zero elsewhere. -/
def kept (G : Set V) (x : V → ℝ) (i : V) := if i ∈ G then x i else 0

end EdgeMeans
