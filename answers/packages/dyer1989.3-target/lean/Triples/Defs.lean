module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.SetTheory.Cardinal.Finite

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

abbrev Parts (a : V → ℤ) (T : ℤ) := { R // Solution a T R }

def ValidList [Fintype V] (a : V → ℤ) (m : ℕ) (T : ℤ) :=
  Fintype.card V = 3*m ∧ Function.Injective a ∧
  (∀ i, T < 4*a i ∧ 2*a i < T) ∧ ∑ i, a i = (m : ℤ)*T

def centred (p : ℕ) (c : ℤ) (i : Fin (3*p)) := c - (3*(p : ℤ)-1)/2 + i.val

abbrev Pairings (x y z : D → ℤ) :=
  { w : Equiv.Perm D × Equiv.Perm D // ∀ i, x (w.1 i) + y (w.2 i) = z i }

def bounded (t : ℤ) (x : D → ℤ) := ∀ i, 0 ≤ x i ∧ x i < t

def shell (f : I → ℤ) (q : ℤ) (x y z : D → ℤ) : Item I D → ℤ
  | .inl i => f i
  | .inr (.inl j) => 3*q + 8*x j + 1
  | .inr (.inr (.inl j)) => 3*q + 8*y j + 2
  | .inr (.inr (.inr j)) => 6*q - (8*z j + 3)

def Separated (f : I → ℤ) (q t : ℤ) (x y z : D → ℤ) :=
  8*t ≤ q ∧ bounded t x ∧ bounded t y ∧ bounded t z ∧
  ∀ i, 3*q + 8*t < f i ∧ f i < 6*q - 8*t

def oddSize (r : ℕ) := if r % 2 = 0 then r+1 else r

def slot {r s : ℕ} (a : Fin r → ℤ) (i : Fin s) : ℤ :=
  if hi : i.val < r then a ⟨i.val, hi⟩ else 0

def index (s : ℕ) (i : Fin s) : ℤ := i.val

def Source {r : ℕ} (a b c : Fin r → ℤ) (t : ℕ) :=
  0 < r ∧ Function.Injective (Sum.elim a (Sum.elim b c)) ∧
  (∀ i, 0 < a i ∧ a i < t ∧ 0 < b i ∧ b i < t ∧ 0 < c i ∧ c i < t) ∧
  (∑ i, a i) + (∑ i, b i) + (∑ i, c i) = (r : ℤ)*t

def tagged {r : ℕ} (a b c : Fin r → ℤ) : Item Empty (Fin r) → ℤ
  | .inl e => e.elim
  | .inr (.inl i) => 8*a i + 1
  | .inr (.inr (.inl i)) => 8*b i + 2
  | .inr (.inr (.inr i)) => 8*c i - 3

def Sharp {r : ℕ} (a b c : Fin r → ℤ) (t m q : ℕ) :=
  let s := oddSize r
  let f := centred (m-s) (4*q)
  let d := fun i => (t : ℤ) - c i
  let A := shell f q (slot (s := s) a) (slot b) (slot d)
  let B := shell f q (index s) (index s) (fun i => 2*index s i)
  let T := 12*(q : ℤ)
  ValidList A m T ∧ ValidList B m T ∧
    Nonempty (Parts A T ≃ Pairings a b d × Parts B T) ∧
    0 < Nat.card (Parts B T) ∧
    Nat.card (Parts A T) = Nat.card (Pairings a b d) * Nat.card (Parts B T) ∧
    Nat.card (Parts A T) / Nat.card (Parts B T) = Nat.card (Pairings a b d) ∧
    (Nonempty (Parts A T) ↔ Nonempty (Pairings a b d))

/-- Padding in which the high entries force the low pairs in increasing index order. -/
def padding (p q D : ℕ) : Item Empty (Fin p) → ℤ
  | .inl e => e.elim
  | .inr (.inl i) => 3*(q : ℤ) + D + 2*i.val + 1
  | .inr (.inr (.inl i)) => 3*(q : ℤ) + D + 2*i.val + 2
  | .inr (.inr (.inr i)) => 6*(q : ℤ) - (2*(D : ℤ) + 4*i.val + 3)

def Direct {r : ℕ} (a b c : Fin r → ℤ) (t m q : ℕ) :=
  let d := fun i => (t : ℤ) - c i
  let f := padding (m-r) q (8*t)
  let A := shell f q a b d
  let T := 12*(q : ℤ)
  ValidList A m T ∧ Nonempty (Parts A T ≃ Pairings a b d) ∧
    Nat.card (Parts A T) = Nat.card (Pairings a b d) ∧
    (Nonempty (Parts A T) ↔ Nonempty (Pairings a b d))

end Triples
-- END SHARED DEFINITIONS
