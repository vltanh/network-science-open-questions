module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CycleExpansion

/-- No two different members of t conflict. -/
def separated {I : Type} (B : I → Finset I) (t : Finset I) :=
  ∀ i ∈ t, ∀ j ∈ t, i ≠ j → j ∉ B i

/-- Terms of degree strictly below the cutoff in the occurrence expansion. -/
def partialMarks {I : Type} (s : Finset I) (z : I → ℂ) (L : ℕ) : ℂ :=
  ∑ t ∈ s.powerset with t.card < L, ∏ i ∈ t, (z i - 1)

/-- Factorial upper bounds for the tail of the occurrence count. -/
def packingTail {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (N : Ω → ℕ) (D : ℕ) (C : ℝ) :=
  ∀ j : ℕ, (∑ ω, if D*j ≤ N ω then p ω else 0) ≤ C^j / (j.factorial : ℝ)

/-- Difference at the leading exponential rate. -/
def step (q : ℝ) (f : ℕ → ℝ) (k : ℕ) := f (k+1) - q * f k

/-- Polynomial loss of degree b at rate s. -/
def small (s : ℝ) (b : ℕ) (f : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |f k| ≤ C*(k+1:ℝ)^b*s^k

/-- Polynomial in the binomial basis. -/
def newton (c : ℕ → ℝ) (p k : ℕ) := ∑ i ∈ range p, c i * k.choose i

end CycleExpansion
