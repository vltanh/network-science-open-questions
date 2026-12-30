module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace GlobalFlow

variable {V : Type}

def cross (c : V → V → ℤ) (A B : Finset V) : ℤ := ∑ x ∈ A, ∑ y ∈ B, c x y

/-- A subset with no outgoing free path in the induced order. -/
def closed (R : V → V → Prop) (U X : Finset V) : Prop :=
  X ⊆ U ∧ ∀ x ∈ X, ∀ y ∈ U, R x y → y ∈ X

def slack (c : V → V → ℤ) (b : V → ℤ) (U X : Finset V) : ℤ :=
  cross c X (U \ X) - ∑ x ∈ X, b x

/-- Total supply vanishes. Every closed cut has slack in the indicated range. -/
def good (R : V → V → Prop) (c : V → V → ℤ) (b : V → ℤ) (U : Finset V) (M : ℤ) : Prop :=
  (∑ x ∈ U, b x) = 0 ∧ ∀ X, closed R U X → slack c b U X ∈ Set.Icc 0 M

def pivot (R : V → V → Prop) (c : V → V → ℤ) (b : V → ℤ)
    (U A : Finset V) (u v : V) : Prop :=
  closed R U A ∧ u ∈ A ∧ v ∈ U \ A ∧ R v u ∧
  ∀ X, closed R U X → u ∈ X → v ∉ X → slack c b U A ≤ slack c b U X

def port (u : V) (r : ℤ) (x : V) := if x = u then r else 0

def left (c : V → V → ℤ) (b : V → ℤ) (B : Finset V) (u : V) (r : ℤ) (x : V) :=
  b x - (∑ y ∈ B, c x y) + port u r x

def right (c : V → V → ℤ) (b : V → ℤ) (A : Finset V) (v : V) (r : ℤ) (x : V) :=
  b x + (∑ y ∈ A, c y x) - port v r x

/-- Ordinary arcs use their given capacity. A free arc uses at most M. -/
def routes (R : V → V → Prop) (c : V → V → ℤ) (b : V → ℤ)
    (U : Finset V) (M : ℤ) (f : V → V → ℤ) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, f x y ∈ Set.Icc 0 (if R x y then M else c x y)) ∧
  ∀ x ∈ U, ∑ y ∈ U, (f x y - f y x) = b x

def splice (c f g : V → V → ℤ) (A : Finset V) (u v : V) (r : ℤ) (x y : V) :=
  if x ∈ A then (if y ∈ A then f x y else c x y)
  else if y ∈ A then (if x = v ∧ y = u then r else 0) else g x y

variable [Fintype V]

def cut (d : V → V → ℤ) (X : Finset V) := cross d X (univ \ X)

def rev (d : V → V → ℤ) (x y : V) := d y x

/-- Total residual capacity of ordered pairs with no free path. -/
def thin (R : V → V → Prop) (d : V → V → ℤ) :=
  ∑ x, ∑ y, if R x y then 0 else d x y

end GlobalFlow
