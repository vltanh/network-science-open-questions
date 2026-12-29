module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TreeDemand

variable {V E : Type}

abbrev Label := Fin 3

def terminal (x i : Label) : ℕ := if x = i then 1 else 3

def pairCost (x y : Label) : ℕ := if x = y then 2 else 4

def price (a : V → Label → ℕ) (b : V → V → ℕ) (u x y v : V) : ℕ :=
  a u 0 + a u 1 + a v 0 + a v 1 +
  2*(a x 0 + a x 2 + a y 1 + a y 2) + b u x + b x y + b y v

def bit (i : Label) : Label := if i = 1 then 1 else 0

def reward (u v : Label) : ℕ := if bit u = 0 ∧ bit v = 1 then 1 else 0

def leftAux (u v : Label) : Label := if reward u v = 1 then 0 else 2

def rightAux (u v : Label) : Label := if reward u v = 1 then 1 else 2

def crossing (u v : Label) : ℕ := if bit u = bit v then 0 else 1

structure Reading (V : Type) where
  a : V → Label → ℕ
  b : V → V → ℕ
  p : Label ⊕ V → Label ⊕ V
  lab : V → Label
  root : p (.inl 0) = .inl 0
  inheritLab : ∀ x y, p (.inr x) = .inr y → lab x = lab y
  hit : ∀ x i, p (.inr x) = .inl i → lab x = i
  minA : ∀ x i, 1 ≤ a x i
  minB : ∀ x y, x ≠ y → 2 ≤ b x y
  shortA : ∀ x i, a x i < 3 → p (.inr x) = .inl i ∨ p (.inl i) = .inr x
  shortB : ∀ x y, x ≠ y → b x y < 4 →
    p (.inr x) = .inr y ∨ p (.inr y) = .inr x ∨
    ∃ i, a x i < 3 ∧ a y i < 3

def charge (D : Reading V) (x : V) : ℕ :=
  (if D.p (.inl 1) = .inr x then 1 else 0) +
  (if D.p (.inl 2) = .inr x then 1 else 0)

def edgeCost (D : Reading V) (z : Fin 6 → V) : ℕ :=
  price D.a D.b (z 0) (z 2) (z 3) (z 1) + price D.a D.b (z 1) (z 4) (z 5) (z 0)

def occurrences [Fintype E] (z : E → Fin 6 → V) (x : V) : ℕ :=
  ∑ e, ∑ j, if z e j = x then 1 else 0

end TreeDemand
-- END SHARED DEFINITIONS
