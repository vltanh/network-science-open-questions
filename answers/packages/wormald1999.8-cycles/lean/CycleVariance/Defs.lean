module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace CycleVariance

def proportional {J : Type} (x y : J → ℝ) : Prop :=
  ∀ a b, x a * y b = x b * y a

def channels {I J : Type} [Fintype I] [Fintype J]
    (f : I → ℝ) (g : J → ℝ) (r : ℝ) :=
  ∏ i, ∏ j, (1-r*f i*g j)

def profile {I : Type} [Fintype I] (f : I → ℝ) (k : ℕ) :=
  ∑ i, (f i)^k

def likelihood (m x : ℝ) (k : ℕ) := Real.exp (-m*x) * (1+x)^k

def mass (m : ℝ) (k : ℕ) := Real.exp (-m) * m^k / k.factorial

end CycleVariance
-- END SHARED DEFINITIONS
