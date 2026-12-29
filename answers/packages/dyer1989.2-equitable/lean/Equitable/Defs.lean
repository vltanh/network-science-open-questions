module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Equitable

variable {I J : Type} [Fintype I] [Fintype J]

/-- The row inner product. -/
def dotRow (x y : J → ℝ) : ℝ := ∑ j, x j * y j

/-- A column sum over a set of rows. -/
def col (A : I → J → ℝ) (S : Finset I) (j : J) : ℝ := ∑ i ∈ S, A i j

/-- Excess over the block prediction for a vertex rectangle. -/
def excess (A : I → J → ℝ) (S : Finset I) (T : Finset J) : ℝ :=
  ∑ j ∈ T, col A S j

end Equitable
-- END SHARED DEFINITIONS
