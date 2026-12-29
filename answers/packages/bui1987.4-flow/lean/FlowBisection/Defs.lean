module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace FlowBisection

def BallCut {V : Type} (D : V → V → ℕ) (r : ℕ) :=
  ∃ u v : V, u ≠ v ∧ ∃ C : Set V,
    (∀ z, D u z ≤ r → z ∈ C) ∧ (∀ z, D v z ≤ r → z ∉ C)

def Necessary {V : Type} (D : V → V → ℕ) (d b r : ℕ) :=
  BallCut D r ∧ ∃ a F : ℕ,
    (r ≤ 1 → a ≤ d+1) ∧ F ≤ (d+1)*d*a ∧ (d+1)*b ≤ F

def Geodesic {V : Type} (D : V → V → ℕ) :=
  ∀ u v : V, ∀ i : ℕ, i ≤ D u v → ∃ z, D u z = i ∧ i + D v z = D u v

def loss (n d b x t : ℝ) := (d+1)*(n*t-b*x)

end FlowBisection
-- END SHARED DEFINITIONS
