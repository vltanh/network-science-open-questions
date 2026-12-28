module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset Filter
open scoped Classical Topology
noncomputable section

namespace SelectiveCoefficients

/-- An absolute moment of the coefficients of a power series at a positive radius. -/
def majorant (a : ℕ → ℝ) (r M : ℝ) :=
  HasSum (fun j : ℕ => |a j| * r^j) M

/-- A coefficient of the Taylor series about one. -/
def moment (a : ℕ → ℝ) (h : ℕ) := ∑' j : ℕ, a j * (j.choose h : ℝ)

/-- An average of polynomial values on the integer interval from k to 2k. -/
def average (w : ℕ → ℕ → ℝ) (P : Polynomial ℝ) (k : ℕ) :=
  ∑ j ∈ range (k+1), w k j * P.eval ((k:ℝ)+j)

/-- Nonnegative normalized weights on the averaging interval. -/
def weights (w : ℕ → ℕ → ℝ) :=
  (∀ k j : ℕ, w k j ≥ 0) ∧ ∀ k : ℕ, ∑ j ∈ range (k+1), w k j = 1

/-- Expansion in x through the term with index p-1, averaged in length. -/
def expansion (w : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (P : ℕ → Polynomial ℝ)
    (p k : ℕ) :=
  ∑ j ∈ range p, average w (P j) k * (x k)^j

/-- Normalized contributions of an optional root tail. -/
def tails (q : ℝ) := 1 + ∑' j : ℕ, (q-1) * q⁻¹^(j+2)

/-- Normalized contributions of a positive connecting length per free dart. -/
def bridge (q : ℝ) := ∑' j : ℕ, q⁻¹^(j+2)

/-- Contribution per internal walk, before summing over endpoints. -/
def port (q a b c : ℝ) :=
  tails q * ((a*b-c)/(q*(q+1)) + c * bridge q * ((q-1)/(q+1)))

end SelectiveCoefficients
