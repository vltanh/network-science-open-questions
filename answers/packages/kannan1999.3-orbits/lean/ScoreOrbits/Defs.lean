module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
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
namespace ScoreOrbits

abbrev Board (V : Type) := (V → ℝ) × (V → V → ℝ)

def bit (a : ℝ) : Prop := a = 0 ∨ a = 1

def layer {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ) (j : ℕ)
    (T : Board V) : Prop :=
  (∀ z, bit (T.1 z)) ∧ (∀ z w, bit (T.2 z w)) ∧
  (∀ z w, T.2 z w + T.2 w z = if z = w then 0 else 1) ∧
  (∀ z, (∑ w ∈ A, T.2 z w) + (∑ w ∈ B, T.2 z w) +
    (1 - T.1 z) + (if z ∈ A then 0 else 2) = s z) ∧
  (∑ x ∈ A, (1 - T.1 x)) = j ∧ (∑ y ∈ B, T.1 y) = j

def forward {V : Type} (T : Board V) (x y : V) : Prop :=
  T.1 x = 1 ∧ T.1 y = 0 ∧ T.2 x y = 1

def back {V : Type} (T : Board V) (x y : V) : Prop :=
  T.1 x = 0 ∧ T.1 y = 1

def unitAt {V : Type} [DecidableEq V] (x z : V) : ℝ :=
  if z = x then 1 else 0

def turn {V : Type} [DecidableEq V] (x y : V) (T : Board V) : Board V :=
  (fun z => T.1 z - unitAt x z + unitAt y z,
   fun z w => T.2 z w - unitAt x z * unitAt y w + unitAt y z * unitAt x w)

def room {V : Type} (A B : Finset V) (s : V → ℝ) (n : ℝ) : Prop :=
  256 ≤ n ∧ n ≤ 3 * A.card ∧ 16 * (A.card : ℝ) ≤ 9 * n ∧
    (B.card : ℝ) ≤ n ∧ ∀ x ∈ A, 7 * n - 8 ≤ 16 * s x

def distance {I : Type} [Fintype I] (u v : I → ℝ) :=
  ∑ i, max (u i - v i) 0

def ticket (h c t m b : ℕ) : ℝ :=
  (1 - 1/(2:ℝ)^h) * (1/2)^(h*t) * (1/2)^(c*t) * (1/2)^(m - (h+c)*t - b) * (1/2)^b

end ScoreOrbits
-- END SHARED DEFINITIONS
