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

namespace TraceOrders

/-- The Taylor polynomial multiplied by n^r. -/
def scaled (r : ℕ) (A : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ range r, A i k * (n : ℝ)^(r - i)

/-- Evaluation of polynomials at nonnegative integral lengths. -/
def values (P : ℕ → Polynomial ℝ) (i k : ℕ) : ℝ :=
  (P i).eval (k : ℝ)

/-- A uniform aggregate expansion. The data T are multiplied by n^r. -/
def Fits (r : ℕ) (s : ℝ) (T : ℕ → ℕ → ℝ) (P : ℕ → Polynomial ℝ) : Prop :=
  ∃ (D : ℝ) (h : ℕ), 0 ≤ D ∧ ∀ n k : ℕ, 0 < n → 0 < k →
    |T n k - scaled r (values P) n k| ≤ D * (k : ℝ)^h * (1 + (n : ℝ)^r / s^k)

/-- Fixed-length Taylor data with polynomial control of the remainder. -/
def Taylor (r : ℕ) (T A : ℕ → ℕ → ℝ) (C : ℝ) (h : ℕ) : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → |T n k - scaled r A n k| ≤ C * (k : ℝ)^h

/-- A rate above the square-root scale carries a positive lower bound. -/
def Detects (q : ℕ) (f : ℕ → ℝ) (w b : ℝ) : Prop :=
  1 < (q : ℝ) * b^2 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, δ * b^k ≤ |f k - w|

/-- The size and length used to distinguish successive powers of the size. -/
def sizeAt (q a t : ℕ) : ℕ := a * q^t
def lengthAt (r t : ℕ) : ℕ := 2 * r * t

end TraceOrders
