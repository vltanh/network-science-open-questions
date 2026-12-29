module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.GCongr


@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace DyadScores

variable {V : Type}
def quad (i j k l : V) := i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

def alt (Z : V → V → ℝ) (i j k l : V) :=
  Z i k - Z j k - (Z i l - Z j l)

def ideal (B : V → V → Prop) (i j : V) : ℝ := if B i j then 1 else 0

def connectedScore (Z : V → V → ℝ) (i j : V) :=
  ∀ k l, quad i j k l → |alt Z i j k l| ≤ 1


def Legal (H L E : V → V → Prop) :=
  Equivalence E ∧ (∀ x y, H x y → E x y) ∧ (∀ x y, L x y → ¬ E x y)

def Apart (H L : V → V → Prop) (i j : V) :=
  ∃ x y, L x y ∧ ((Relation.EqvGen H x i ∧ Relation.EqvGen H y j) ∨
    (Relation.EqvGen H x j ∧ Relation.EqvGen H y i))

def residual (n q x y w : ℝ) := w - (x + y - q) / (n - 2)

def centered [Fintype V] (d e : V → ℝ) :=
  (∑ i, d i * e i) - (∑ i, d i) * (∑ i, e i) / (Fintype.card V : ℝ)

def fit (m x y gap : ℝ) := gap^2 * (x + y - (x-y)^2 / m)

def matchRows {I : Type} (A : V → V → I → ℝ) (b : ℝ) (i j : V) :=
  ∀ k, |A i j k| ≤ b

end DyadScores
-- END SHARED DEFINITIONS
