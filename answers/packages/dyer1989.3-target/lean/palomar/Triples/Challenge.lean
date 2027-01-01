module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.SetTheory.Cardinal.Finite

/-!
A partition is represented by its same-block relation on labelled entries. The charge
lemmas and source tags give a bijection at target 84m. Constant padding gives the
exact factorial multiplier for repetitions at a prescribed target power. The target floor
and endpoint concern distinct entries in the strict quarter-to-half interval.
A residue criterion describes the targets attained at each order.
For the sharp reduction a numerical matching assigns each third-class index its
first and second partners by permutations. A zero slot makes the boundary size odd.
The high entries force this matching, leaving a consecutive interval with a partition.
The primary and normalization queries have target 12q. Their solution counts give the
matching count by exact division, including for the stated powers and rational slopes.
For the direct reduction each high padding entry forces an adjacent pair of low
entries. This gives a unique extension and a bijection at every rational slope above 24.
-/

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

theorem filler (p : ℕ) (c : ℤ) (hp : p % 2 = 1) :
    Function.Injective (centred p c) ∧
    (∑ i, centred p c i) = (p : ℤ)*(3*c) ∧ Nonempty (Parts (centred p c) (3*c)) := by sorry

theorem targetFloor (V : Type) [Fintype V] (a : V → ℤ) (m : ℕ) (T : ℤ)
    (hm : 0 < m) (h : ValidList a m T) : 18*(m : ℤ)-6 < T := by sorry

theorem endpoint (m : ℕ) (hm : 0 < m) :
    (∀ (V : Type) [Fintype V] (a : V → ℤ), ValidList a m (18*m) →
      m % 2 = 1 ∧ (∃ e : V ≃ Fin (3*m), ∀ i, a i = centred m (6*m) (e i)) ∧
      Nonempty (Parts a (18*m))) ∧
    (m % 2 = 1 → ValidList (centred m (6*m)) m (18*m) ∧
      Nonempty (Parts (centred m (6*m)) (18*m))) := by sorry

theorem separation (I D : Type) (f : I → ℤ) (q t : ℤ) (x y z : D → ℤ)
    (h : Separated f q t x y z) (i : D) (v w : Item I D) :
    shell f q x y z (third i) + shell f q x y z v + shell f q x y z w = 12*q ↔
      ∃ j k, x j + y k = z i ∧
        ((v = first j ∧ w = second k) ∨ (w = first j ∧ v = second k)) := by sorry

theorem factor (I D : Type) [Fintype I] [Fintype D] (f : I → ℤ) (q t : ℤ)
    (x y z : D → ℤ) (h : Separated f q t x y z) :
    Nonempty (Parts (shell f q x y z) (12*q) ≃ Pairings x y z × Parts f (12*q)) ∧
    Nat.card (Parts (shell f q x y z) (12*q)) =
      Nat.card (Pairings x y z) * Nat.card (Parts f (12*q)) := by sorry

theorem normal (s : ℕ) :
    Nat.card (Pairings (index s) (index s) (fun i => 2*index s i)) = 1 := by sorry

theorem adjunction (r : ℕ) (x y z : Fin r → ℤ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    Nonempty (Pairings (slot (s := oddSize r) x) (slot y) (slot z) ≃ Pairings x y z) := by sorry

theorem sharp (r t m q : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t)
    (hm : 8*t ≤ m) (he : m % 2 = 0) (hq : 3*m + 16*t ≤ 2*q) :
    Sharp a b c t m q := by sorry

theorem power (r t h : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t) (hh : 1 ≤ h) :
    let D := 8*t
    let m := D^h
    let q := 3*m/2 + D
    0 < D ∧ D % 2 = 0 ∧ 12*q = 18*m + 12*D ∧ Sharp a b c t m q := by sorry

theorem slope (r t u v : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t)
    (hv : 0 < v) (hu : 18*v < u) :
    let D := 8*t
    let m := 12*v*D
    let q := u*D
    0 < m ∧ v*(12*q) = u*m ∧ Sharp a b c t m q := by sorry

theorem tags (r t : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t) :
    let A := tagged a b c
    let B := 8*(t : ℤ)
    Function.Injective A ∧ (∀ i, 0 ≤ A i ∧ A i ≤ B) ∧
    Fintype.card (Item Empty (Fin r)) = 3*r ∧ (∑ i, A i) = (r : ℤ)*B ∧
    Nonempty (Parts A B ≃ Pairings a b (fun i => (t : ℤ) - c i)) := by sorry

theorem multiplicity (I D : Type) [Fintype I] [Fintype D] (a : I → ℤ) (B T : ℤ) :
    let A := value a B T (fun _ : D => 0)
    Nonempty (Parts A (3*T) ≃ (Equiv.Perm D × Equiv.Perm D) × Parts a B) ∧
    Nat.card (Parts A (3*T)) = (Fintype.card D).factorial ^ 2 * Nat.card (Parts a B) := by sorry

theorem parsimonious (r t : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t) :
    let p := 16*t+84
    let m := r+p
    let A := value (tagged a b c) (8*t) (28*m) (coord p)
    84*m ≤ m^2 ∧ ValidList A m (84*m) ∧
      Nonempty (Parts A (84*m) ≃ Pairings a b (fun i => (t : ℤ) - c i)) := by sorry

theorem repeatedSource (r t h : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t) (hh : 1 ≤ h) :
    let T := 84*(r+32*t)
    let p := T^h-r
    let A := value (fun i => tagged a b c i + 8*t) (32*t) (28*(r+32*t)) (fun _ : Fin p => 0)
    let M := Pairings a b (fun i => (t : ℤ) - c i)
    Fintype.card (Item (Item Empty (Fin r)) (Fin p)) = 3*T^h ∧
      (∀ i, (T : ℤ) < 4*A i ∧ 2*A i < T) ∧ (∑ i, A i) = ((T^h : ℕ) : ℤ)*T ∧
      Nat.card (Parts A T) = p.factorial ^ 2 * Nat.card M ∧
      (Nonempty (Parts A T) ↔ Nonempty M) := by sorry

theorem forced (p q D : ℕ) (hq : D + 2*p ≤ q) :
    let f := padding p q D
    let T := 12*(q : ℤ)
    ValidList f p T ∧ (∀ i, 3*(q : ℤ) + D < f i ∧ f i < 6*(q : ℤ) - D) ∧
      Solution f T (extend (fun _ _ : Empty => False)) ∧
      Nat.card (Parts f T) = 1 := by
  sorry

theorem direct (r t m q : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t)
    (hm : r ≤ m) (hq : 2*(m-r) + 8*t ≤ q) :
    Direct a b c t m q := by
  sorry

theorem directPower (r t h : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t) (hh : 1 ≤ h) :
    let D := 8*t
    let m := D^h
    let q := 2*m + D
    0 < D ∧ 12*q = 24*m + 12*D ∧ Direct a b c t m q := by
  sorry

theorem directSlope (r t u v : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t)
    (hv : 0 < v) (hu : 24*v < u) :
    let D := 8*t
    let m := 12*v*D
    let q := u*D
    0 < m ∧ v*(12*q) = u*m ∧ Direct a b c t m q := by
  sorry

theorem attainable (V : Type) [Fintype V] (m : ℕ) (T : ℤ)
    (hm : 0 < m) (hc : Fintype.card V = 3*m) :
    ((∃ a : V → ℤ, ValidList a m T) ↔ 18*(m : ℤ)+6 ≤ T+3*(T%4)) ∧
    ((∃ a : V → ℤ, ValidList a m T ∧ Nonempty (Parts a T)) ↔
      18*(m : ℤ)+6 ≤ T+3*(T%4)) := by
  sorry

theorem minimumTarget (V : Type) [Fintype V] (m : ℕ) (hm : 0 < m)
    (hc : Fintype.card V = 3*m) :
    let T := 18*(m : ℤ) - (if m % 2 = 0 then 1 else 3)
    IsLeast {B : ℤ | ∃ a : V → ℤ, ValidList a m B} T ∧
      ∃ a : V → ℤ, ValidList a m T ∧ Nonempty (Parts a T) := by
  sorry

end TriplesChallenge
