module

public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace WalkTypes

/-- Survival mass at each state of a finite transition matrix. -/
def survive {I : Type} [Fintype I] (B : I → I → ℝ) : ℕ → I → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun x => ∑ y, B x y * survive B n y

/-- Average with the law of the reduced length of a word of duration t. -/
def avg (p : ℕ → ℕ → ℝ) (t : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (t + 1), p t k * f k

/-- Lazy radial transition on the regular tree of degree q + 1. -/
def radial (q : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  f k / 2 + (if k = 0 then f 1 / 2 else (q * f (k+1) + f (k-1)) / (2 * (q+1)))

/-- Geometric moment ratio away from the root. -/
def rate (q z : ℝ) : ℝ :=
  1/2 + (q * z + z⁻¹) / (2 * (q+1))

/-- Coefficient of the constant sequence at order i. -/
def unitCoeff (i : ℕ) : ℝ :=
  if i = 0 then 1 else 0

/-- Total normalized coefficient for reduced length k, grouped by compressed length. -/
def layer (u : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ range (k + 1), u k m

/-- Order r extraction at sample size a times 2 to the L. -/
def sample (a L : ℕ) : ℝ := (a : ℝ) * 2 ^ L

/-- The trace multiplied by the sampling size to order r, after centering. -/
def centered (r : ℕ) (U : ℕ → ℕ → ℝ) (a L : ℕ) : ℝ :=
  sample a L ^ r * (U a L - 1)

/-- Polynomial in the scaling parameter for a finite trace expansion. -/
def expansion (r b : ℕ) (p : ℕ → ℕ → ℝ) (u : ℕ → ℕ → ℕ → ℝ) (a L : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), (avg p (b*L) (layer (u (r-j))) - unitCoeff (r-j)) * sample a L ^ j

end WalkTypes
