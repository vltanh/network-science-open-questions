module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace OrbitCuts

def mass {X : Type} (p : X → ℝ) (S : Finset X) : ℝ := ∑ x ∈ S, p x

def separated {X : Type} (S : Finset X) (x y : X) : Prop :=
  (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)

/-- Expected edge use for two independent endpoints of law p. -/
def load {X E : Type} [Fintype X] (p : X → ℝ) (R : X → X → E → ℝ) (e : E) : ℝ :=
  ∑ x, ∑ y, p x * p y * R x y e

def orbit {E I : Type} [Fintype E] (o : E → I) (e : E) : Finset E :=
  univ.filter fun f => o f = o e

def conductance {X E : Type} [Fintype E] (p : X → ℝ) (S : Finset X) (T : Finset E) : ℝ :=
  T.card / (2 * (Fintype.card E : ℝ) * mass p S)

/-- A walk of prescribed length in a relation. -/
inductive Steps {X : Type} (R : X → X → Prop) : ℕ → X → X → Prop
  | nil (x : X) : Steps R 0 x x
  | cons {n : ℕ} {x y z : X} (h : R x y) (w : Steps R n y z) : Steps R (n+1) x z

def hd {J A : Type} [Fintype J] (x y : J → A) : ℕ :=
  (univ.filter fun i => x i ≠ y i).card

def rich (A : Type) : Prop :=
  ∀ x y : A, ∃ z, z ≠ x ∧ z ≠ y

def combined {J A B C : Type} [Fintype J] (V : (J → B) × C → (J → B) × C → Prop)
    (x y : (J → A) × (J → B) × C) : Prop :=
  (hd x.1 y.1 = 1 ∧ hd x.2.1 y.2.1 = 1) ∨ (x.1 = y.1 ∧ V x.2 y.2)

/-- Walk counts under Cartesian product. -/
def weave (a b : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range (n+1), n.choose i * a i * b (n-i)

def horizontal (D q r N : ℕ) : ℕ := D^2 * (q-1) * (r-1) * N

def vertical (D r b : ℕ) : ℕ := 2*b*(r-1)^D

def upper (a q : ℝ) : ℝ := a * (q+1) / (2*(q-1))

end OrbitCuts
