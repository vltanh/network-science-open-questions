module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CycleTrace

/-- The trace minus its leading term, scaled by the size to the requested order. -/
def Expansion (r q : ℕ) (T A : ℕ → ℕ → ℝ) (C : ℝ) (h : ℕ) : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k →
    |T n k - ∑ i ∈ range r, A i k * (n : ℝ)^(r-i)| ≤ C * (k : ℝ)^h * (q : ℝ)^k

/-- The combined error when the polynomial part at each positive order vanishes. -/
def Fits (r q : ℕ) (s : ℝ) (T : ℕ → ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (h : ℕ), 0 ≤ C ∧ ∀ n k : ℕ, 0 < n → 0 < k →
    |T n k| ≤ C * (k : ℝ)^h * ((q : ℝ)^k + (n : ℝ)^r * s^k)

/-- The maximum growth observed through each index detects the indicated radii. -/
def Detects (r q : ℕ) (A : ℕ → ℕ → ℝ) (μ : ℕ → ℝ) : Prop :=
  ∀ i < r, ∀ x : ℝ, (q : ℝ)^r ≤ x →
    (∃ (C : ℝ) (h : ℕ), 0 ≤ C ∧ ∀ j ≤ i, ∀ k : ℕ, 0 < k →
       |A j k|^(2*r) ≤ C * (k : ℝ)^h * x^k) → μ i ^ (2*r) ≤ x

/-- Test on the cumulative nonbacktracking radii of feasible graphs. -/
def Test (r q : ℕ) (μ : ℕ → ℝ) : Prop :=
  ∀ i < r, μ i ^ (2*r) ≤ (q : ℝ)^(r+i)

end CycleTrace
