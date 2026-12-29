module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Critical

variable {I E : Type}

def supports (F : I → Fin 3 → Finset (Finset I)) (S : Finset I) :=
  ∀ i ∈ S, ∀ j, ∃ e ∈ F i j, e ⊆ S

def rows (R : Finset I) (a b : E → I → ℝ) (e : E) :=
  R.filter fun i => a e i ≠ 0 ∨ b e i ≠ 0

def projects (P : Finset E) (a b : E → I → ℝ) (i : I) (x y : ℝ) :=
  ∃ w : E → ℝ, (∑ e ∈ P, w e * a e i) = x ∧ (∑ e ∈ P, w e * b e i) = y

def rate (x : ℝ) :=
  x * Real.log x - (1-x) * Real.log (1-x) - 2*x

end Critical
-- END SHARED DEFINITIONS
