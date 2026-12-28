module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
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

namespace FlipProfiles

/-- Crossing indicator for a cut. -/
def cross (a b : Bool) : ℕ := if a = b then 0 else 1

/-- Real quadratic increment of a complementary flip. -/
def change (a b c w : ℝ) := 2*(a-w)*(b-c)

/-- Increasing transform for the complementary eigenvalue. -/
def scale (a x : ℝ) := a*x/(a+x)

/-- Discounted increments. -/
def noise (q : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => q * noise q z i + z i

/-- Complement of the matching with partner function M. -/
def adj {V : Type} (M : V → V) (a b : V) := a ≠ b ∧ M a ≠ b

/-- Legal flip along an ordered walk in the complement. -/
def legal {V : Type} (M : V → V) (a b c w : V) :=
  adj M a b ∧ adj M b c ∧ adj M c w ∧ a ≠ c ∧ b ≠ w ∧ a ≠ w ∧
    ¬ adj M a c ∧ ¬ adj M b w

/-- Probability shortfall for a likelihood ratio. -/
def loss (z : ℝ) := max (1-z) 0

/-- Mass that a statistic assigns to k. -/
def atom {I : Type} [Fintype I] (p : I → ℝ) (X : I → ℕ) (k : ℕ) :=
  ∑ i, if X i = k then p i else 0

/-- Total variation for a density relative to a probability vector. -/
def deficit {I : Type} [Fintype I] (p D : I → ℝ) :=
  ∑ i, p i * loss (D i)

end FlipProfiles
