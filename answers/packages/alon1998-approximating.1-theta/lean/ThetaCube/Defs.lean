module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ThetaCube

def Avoid {V : Type} {k : ℕ} (R : V → V → Prop) (x : Fin k → V) : Prop :=
  ∀ i j, ¬ R (x i) (x j)

def words {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V) (k : ℕ) :=
  univ.filter (fun x : Fin k → V => (∀ i, x i ∈ S) ∧ Avoid R x)

def keep {V : Type} (R : V → V → Prop) (S : Finset V) (x : V) :=
  S.filter (fun y => ¬ R x y)

def thinning {V : Type} (R : V → V → Prop) (b : ℕ) (q : ℝ) : Prop :=
  ∀ S : Finset V, b < S.card → ∃ x ∈ S, ((keep R S x).card : ℝ) ≤ q * S.card

def anyEdge {V : Type} (R : V → V → Prop) (m : ℕ)
    (x y : Fin m → V) : Prop := ∃ t, R (x t) (y t)

def pairing {I : Type} [Fintype I] (u v : I → ℝ) := ∑ i, u i * v i

def tensor {V I : Type} {m : ℕ} (u : V → I → ℝ) (x : Fin m → V) (z : Fin m → I) :=
  ∏ t, u (x t) (z t)

def nbr {V : Type} (M : V → V → ℝ) (S : Finset V) (i : V) :=
  S.filter (fun j => i ≠ j ∧ M i j ≠ 0)

def free {V : Type} (M : V → V → ℝ) : ℕ → Finset V → Prop
  | 0, _ => False
  | k+1, S => ∀ i ∈ S, free M k (nbr M S i)

def deficit (d : ℝ) (n : ℕ) :=
  ∑ i ∈ range n, d^(i+2)

end ThetaCube
-- END SHARED DEFINITIONS
