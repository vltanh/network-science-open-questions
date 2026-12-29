module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace RootTest

variable {V : Type}

def transfer {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ[ℝ] H) : List (H →ₗ[ℝ] H) → H →ₗ[ℝ] H
  | [] => T
  | D :: Ds => T.comp (D.comp (transfer T Ds))

def SymmetricMap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →ₗ[ℝ] H) := ∀ x y, inner ℝ (T x) y = inner ℝ x (T y)

def PositiveMap {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : H →ₗ[ℝ] H) := ∀ x, x ≠ 0 → 0 < inner ℝ x (D x)

def act [Fintype V] (P : V → V → ℝ) (x : V → ℝ) (i : V) := ∑ j, P i j * x j

def equalScores [Fintype V] (P : V → V → ℝ) (x y : V → ℝ) (r s : ℕ) :=
  ∀ i, x i ^ r * act P x i ^ s = y i ^ r * act P y i ^ s

def evenReach (P : V → V → ℝ) :=
  ∀ i j, Relation.ReflTransGen (fun a b => ∃ c, 0 < P a c ∧ 0 < P b c) i j

def same (a r s : ℕ) (x : ℝ) :=
  (1+x^a)^r * (1-x^(a+1))^s

def opposite (a r s : ℕ) (x : ℝ) :=
  (1-x^a)^r * (1+x^(a+1))^s

def isolation (e : ℕ) (A : ℝ) :=
  (((1/2 : ℝ)^(e-2))^2 / ((e : ℝ)^6 * A))^4

end RootTest
-- END SHARED DEFINITIONS
