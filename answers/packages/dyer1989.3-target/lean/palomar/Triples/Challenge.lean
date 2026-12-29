module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical

-- BEGIN SHARED DEFINITIONS
namespace Triples

variable {I D V : Type}

abbrev Item (I D : Type) := I ⊕ D ⊕ D ⊕ D

abbrev base (x : I) : Item I D := Sum.inl x
abbrev first (i : D) : Item I D := Sum.inr (.inl i)
abbrev second (i : D) : Item I D := Sum.inr (.inr (.inl i))
abbrev third (i : D) : Item I D := Sum.inr (.inr (.inr i))

def key : D ⊕ D ⊕ D → D
  | .inl i => i
  | .inr (.inl i) => i
  | .inr (.inr i) => i

def value (a : I → ℤ) (B T : ℤ) (z : D → ℤ) : Item I D → ℤ
  | .inl x => T + 7*(3*a x-B)
  | .inr (.inl i) => T + 7*z i + 1
  | .inr (.inr (.inl i)) => T + 7*z i + 2
  | .inr (.inr (.inr i)) => T - 14*z i - 3

def charge (z : D → ℤ) : Item I D → ℤ
  | .inl _ => 0
  | .inr (.inl i) => (z i)^2
  | .inr (.inr (.inl i)) => (z i)^2
  | .inr (.inr (.inr i)) => -2 * (z i)^2

def extend (R : I → I → Prop) : Item I D → Item I D → Prop
  | .inl x, .inl y => R x y
  | .inr i, .inr j => key i = key j
  | _, _ => False

def restrictToInput (R : Item I D → Item I D → Prop) (x y : I) := R (base x) (base y)

def Solution (a : V → ℤ) (t : ℤ) (R : V → V → Prop) :=
  (∀ i j, R i j → R j = R i) ∧
  ∀ i, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a i + a j + a k = t ∧
    ∀ u, R i u ↔ u = i ∨ u = j ∨ u = k

noncomputable def row [Fintype V] (R : V → V → Prop) (f : V → ℤ) (i : V) :=
  ∑ j, if R i j then f j else 0

def coord (p : ℕ) (i : Fin p) : ℤ := (i.val : ℤ) - ↑(p / 2)

end Triples
-- END SHARED DEFINITIONS

open Triples
open scoped Classical

namespace TriplesChallenge

theorem zeroRows (U : Type) [Fintype U] (a f : U → ℤ) (t : ℤ)
    (R : U → U → Prop) (hr : Solution a t R) (hz : ∑ i, f i = 0)
    (h : ∀ i j k, a i + a j + a k = t → 0 ≤ f i + f j + f k) :
    ∀ i, row R f i = 0 := by sorry

theorem localCharge (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (u v w : Item I D)
    (he : value a B T z u + value a B T z v + value a B T z w = 3*T) :
    0 ≤ charge z u + charge z v + charge z w := by sorry

theorem aligned (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (hi : Function.Injective z) (i : D) (v w : Item I D)
    (he : value a B T z (first i) + value a B T z v + value a B T z w = 3*T)
    (hz : charge (I := I) z (first i) + charge z v + charge z w = 0) :
    (v = second i ∧ w = third i) ∨ (v = third i ∧ w = second i) := by sorry

theorem restriction (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (S : Item I D → Item I D → Prop) (hs : Solution (value a B T z) (3*T) S) :
    Solution a B (restrictToInput S) ∧ ∀ i j, ¬ S (base i) (Sum.inr j) := by sorry

theorem extension (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (R : I → I → Prop) (hr : Solution a B R) :
    Solution (value a B T z) (3*T) (extend R) := by sorry

theorem bijection (I D : Type) [Fintype I] [Fintype D]
    (a : I → ℤ) (B T : ℤ) (z : D → ℤ) (hi : Function.Injective z) :
    Set.BijOn (extend (D := D)) {R | Solution a B R}
      {S | Solution (value a B T z) (3*T) S} := by sorry

theorem total (I D : Type) [Fintype I] [Fintype D]
    (a : I → ℤ) (B T : ℤ) (z : D → ℤ) (r : ℕ)
    (hn : Fintype.card I = 3*r) (ht : ∑ i, a i = (r : ℤ)*B) :
    Fintype.card (Item I D) = 3*(r + Fintype.card D) ∧
    ∑ u, value a B T z u = ((r : ℤ) + Fintype.card D)*(3*T) := by sorry

theorem linear (I : Type) (a : I → ℤ) (B : ℤ) (r p : ℕ)
    (hr : 1 ≤ r) (hp : 2*B ≤ (p : ℤ))
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ B) (hi : Function.Injective a) :
    Function.Injective (coord p) ∧
    Function.Injective (value a B (28*(r+p : ℤ)) (coord p)) ∧
    ∀ u, 21*(r+p : ℤ) < value a B (28*(r+p : ℤ)) (coord p) u ∧
      value a B (28*(r+p : ℤ)) (coord p) u < 42*(r+p : ℤ) := by sorry

theorem repetition (I D : Type) (a : I → ℤ) (B r : ℤ)
    (hr : 1 ≤ r) (hB : 0 ≤ B) (ha : ∀ i, 0 ≤ a i ∧ 2*a i ≤ B) :
    (∀ u, 21*(r+B) < value a B (28*(r+B)) (fun _ : D => 0) u ∧
      value a B (28*(r+B)) (fun _ : D => 0) u < 42*(r+B)) ∧
    ((∃ S, Solution (value a B (28*(r+B)) (fun _ : D => 0)) (84*(r+B)) S) ↔
      ∃ R, Solution a B R) := by sorry

end TriplesChallenge
