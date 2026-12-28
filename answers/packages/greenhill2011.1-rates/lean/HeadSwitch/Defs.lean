module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HeadSwitch

/-- Sum of squares with counting measure. -/
def sumSquares {X : Type} [Fintype X] (x : X → ℝ) : ℝ := ∑ i, x i ^ 2

/-- Sum of the coordinates in a contrast. -/
def combined {I : Type} [Fintype I] (g : I → ℝ) := ∑ i, g i

/-- Energy of a subcollection of pair resampling errors. -/
def selected {I : Type} [Fintype I] (b : I → Prop) (x : I → ℝ) : ℝ :=
  ∑ i, if b i then x i ^ 2 else 0

/-- Cubic term in the drift, in row and column coordinates. -/
def cube {V : Type} [Fintype V] (A : V → V → ℝ) (i j : V) :=
  ∑ k, ∑ l, A i l * A k j * A k l

/-- Loss minus gain of a cell for switches allowing the diagonal. -/
def flow {V : Type} [Fintype V] (A : V → V → ℝ) (i j : V) :=
  ∑ k, ∑ l, (A i j * A k l * (1-A i l) * (1-A k j) -
    (1-A i j) * (1-A k l) * A i l * A k j)

/-- The bilinear form xᵀMy. -/
def form {V : Type} [Fintype V] (M : V → V → ℝ) (x y : V → ℝ) :=
  ∑ i, ∑ j, M i j * x i * y j

/-- Sum of squares of matrix entries. -/
def normSq {V : Type} [Fintype V] (M : V → V → ℝ) := ∑ i, ∑ j, (M i j)^2

/-- Discounted sequence of innovations. -/
def noise (q : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => q * noise q z i + z i

end HeadSwitch
