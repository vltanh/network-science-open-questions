module

public import Mathlib.Analysis.SpecialFunctions.Exp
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
namespace Forecast

def mass (a : ℕ → ℝ) (m n : ℕ) : ℝ := ∑ j ∈ range n, a (m+j)

def envelope (r : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 + a 0
  | n+1 => r * envelope r a n + a (n+1)

def drops (b : ℕ → ℝ) (i : ℕ) := b i - b (i+1)

def separated (f x y : ℝ) : ℝ := if f/4 ≤ |x-y| then 1 else 0

def paired (a b c d : ℝ) :=
  (max (a+c) (b+d) + max (a+d) (b+c)) / 2

def before {V : Type} [Fintype V] (w x y : V → ℝ) :=
  2 * ∑ i, w i * max (x i) (y i)

def afterPair {V : Type} [Fintype V] (w x y : V → ℝ) :=
  ∑ i, ∑ j, w i * w j * paired (x i) (y i) (x j) (y j)

def residual {V : Type} [Fintype V] (w z : V → ℝ) := ∑ i, w i * (z i)^2

def influence {V : Type} [Fintype V] (w u : V → ℝ) :=
  ∑ i, w i / (1+(u i)^2)

end Forecast
-- END SHARED DEFINITIONS
