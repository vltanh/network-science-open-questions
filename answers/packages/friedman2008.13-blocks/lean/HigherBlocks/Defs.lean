module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.Compact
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

namespace HigherBlocks

variable {V : Type} [Fintype V]

/-- A nonnegative probability weight on a finite state space. -/
def probability (p : V → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Expectation in the weight p. -/
def av (p x : V → ℝ) := ∑ i, p i * x i

/-- Squared norm in the weight p. -/
def en (p x : V → ℝ) := ∑ i, p i * (x i)^2

/-- The mass of the positive support. -/
def mass (p x : V → ℝ) := ∑ i, if 0 < x i then p i else 0

/-- The positive part. -/
def up (x : V → ℝ) (i : V) := max (x i) 0

/-- Product of the squared norms of the two sign parts. -/
def balance (p x : V → ℝ) := en p (up x) * en p (up (-x))

/-- Support bound from the mean and the centered norm. -/
def cap (p : V → ℝ) (β : ℝ) (x : V → ℝ) := β + (1-β) * mass p x

/-- Matrix action on real functions. -/
def act (T : V → V → ℝ) (x : V → ℝ) (i : V) := ∑ j, T i j * x j

/-- Pairing of x with T applied to y. -/
def form (p : V → ℝ) (T : V → V → ℝ) (x y : V → ℝ) :=
  ∑ i, p i * x i * act T y i

/-- Entrywise domination by a nonnegative matrix. -/
def below (C T : V → V → ℝ) := ∀ i j, 0 ≤ C i j ∧ C i j ≤ T i j

/-- Squared covariance bound with respect to p. -/
def mixes (p : V → ℝ) (T : V → V → ℝ) (β : ℝ) :=
  ∀ x y, (form p T x y - av p x * av p y)^2 ≤
    β^2 * (en p x - (av p x)^2) * (en p y - (av p y)^2)

end HigherBlocks
