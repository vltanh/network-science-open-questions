module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Entrance

def marked {V : Type} [Fintype V] (a : V → ℝ) (u : ℝ) :=
  univ.filter (fun i => a i ≤ u)

def work {V : Type} [Fintype V] (y a : V → ℝ) (u : ℝ) :=
  ∑ i ∈ marked a u, y i

def horizon {V : Type} [Fintype V] (y a : V → ℝ) (s q : ℝ) : ℕ → ℝ
  | 0 => s/q
  | n + 1 => (s + work y a (horizon y a s q n))/q

def drift {V : Type} [Fintype V] (y : V → ℝ) (q u : ℝ) :=
  (∑ i, y i * (1 - Real.exp (-(u*y i)))) - q*u

def size {V : Type} [Fintype V] (y : V → ℝ) :=
  ∑ i, y i * (min (y i) 1)^2

def squareSum (c : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, (c i)^2

def late {Ω : Type} (B : Ω → ℝ → ℝ) (M T : Ω → ℝ) : Set Ω :=
  {ω | T ω ≤ 1/2 ∧ ∃ e : ℝ, 0 < e ∧ ∀ u ∈ Set.Icc (0 : ℝ) (1/2), B ω u ≤ M ω - e}

end Entrance
-- END SHARED DEFINITIONS
