module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.Order.Floor.Ring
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

namespace DirectTraces

def nodes (d : ℕ) : Finset ℕ := Icc 1 d

/-- Ideal denominators at the positive interpolation nodes. -/
def ideal (d i : ℕ) : ℝ := 32*(d:ℝ)^3/(i:ℝ)^2

/-- Integer samples of parity b with a decreasing additive correction. -/
def sample (d b i : ℕ) : ℕ := 2 * ⌈ideal d i / 2⌉₊ + 4*(d-i) + b

def weight (d : ℕ) (n : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∏ j ∈ (nodes d).erase i, n i / |n i - n j|

def point (n : ℕ → ℝ) (i : ℕ) : ℂ := if i = 0 then 0 else (n i : ℂ)⁻¹

/-- Quantities needed to control the Lagrange basis near zero. -/
def Grid (d : ℕ) (n : ℕ → ℝ) : Prop :=
  (∀ i ∈ nodes d, 0 < n i) ∧ Set.InjOn n (nodes d : Set ℕ) ∧
  (∑ i ∈ nodes d, n i) ≤ 72*(d:ℝ)^3 ∧
  ∀ i ∈ nodes d, weight d n i ≤ 2

/-- Two normalized trace averages with common leading coefficients. -/
def Matched (n k : ℕ) (C : ℝ) (a b : ℝ) : Prop :=
  ∃ main : ℝ, |a - main| ≤ C * (k:ℝ)^6 / n^2 ∧ |b - main| ≤ C * (k:ℝ)^6 / n^2

end DirectTraces
