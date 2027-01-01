module

public import Mathlib.Data.Nat.Find
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.SetTheory.Cardinal.Finite

/-!
A partition is the relation of belonging to the same block. The integer mean
bound determines the attainable targets. A middle list gives a partition at
each attainable target and leaves a prescribed margin for a matching shell.
Splitting at the high entries gives the exact count by division. A middle
list of forced pairs gives a bijection. The charge construction extends arbitrary
input partitions, and repeated entries yield a factorial multiplier.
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

/-- A row consists of two entries and their complement at target T. -/
def triples (T : ℤ) (x y : D → ℤ) : Item Empty D → ℤ
  | .inl e => e.elim
  | .inr (.inl i) => x i
  | .inr (.inr (.inl i)) => y i
  | .inr (.inr (.inr i)) => T - x i - y i

/-- One-based partner of i.val+1 in a row of the middle list. -/
def partner {p : ℕ} (i : Fin p) : ℤ :=
  if 2*(i.val+1) ≤ p then (p : ℤ)+1 - 2*(i.val+1)
  else 2*(p : ℤ)+2 - ↑(p%2) - 2*(i.val+1)

def bands (p : ℕ) (T D : ℤ) :=
  triples T (fun i : Fin p => T/4 + D + i.val + 1)
    (fun i => T/4 + D + p + partner i)

/-- Consecutive low pairs, with the high entries in decreasing order. -/
def padding (p : ℕ) (T D : ℤ) :=
  triples T (fun i : Fin p => T/4 + D + 2*i.val + 1)
    (fun i => T/4 + D + 2*i.val + 2)

def shell (f : I → ℤ) (T : ℤ) (x y z : D → ℤ) : Item I D → ℤ
  | .inl i => f i
  | .inr (.inl j) => T/4 + 8*x j + 1
  | .inr (.inr (.inl j)) => T/4 + 8*y j + 2
  | .inr (.inr (.inr j)) => T - 2*(T/4) - (8*z j + 3)

def Separated (f : I → ℤ) (T t : ℤ) (x y z : D → ℤ) :=
  0 < t ∧ 24*t ≤ T - 3*(T/4) ∧ bounded t x ∧ bounded t y ∧ bounded t z ∧
  ∀ i, T/4 + 8*t < f i ∧ f i < T - 2*(T/4) - 8*t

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

def Sharp {r : ℕ} (a b c : Fin r → ℤ) (t m : ℕ) (T : ℤ) :=
  let f := bands (m-r) T (8*t)
  let d := fun i => (t : ℤ) - c i
  let A := shell f T a b d
  let B := shell f T (index r) (index r) (fun i => 2*index r i)
  ValidList A m T ∧ ValidList B m T ∧
    Nonempty (Parts A T ≃ Pairings a b d × Parts B T) ∧
    0 < Nat.card (Parts B T) ∧
    Nat.card (Parts A T) = Nat.card (Pairings a b d) * Nat.card (Parts B T) ∧
    Nat.card (Parts A T) / Nat.card (Parts B T) = Nat.card (Pairings a b d) ∧
    (Nonempty (Parts A T) ↔ Nonempty (Pairings a b d))

def Direct {r : ℕ} (a b c : Fin r → ℤ) (t m : ℕ) (T : ℤ) :=
  let f := padding (m-r) T (8*t)
  let d := fun i => (t : ℤ) - c i
  let A := shell f T a b d
  ValidList A m T ∧ Nonempty (Parts A T ≃ Pairings a b d) ∧
    Nat.card (Parts A T) = Nat.card (Pairings a b d) ∧
    (Nonempty (Parts A T) ↔ Nonempty (Pairings a b d))

/-- Trial j of the doubling search from r+1. -/
def trial (r j : ℕ) := (r+1)*2^j

/-- The least successful exponent for a target evaluated at successive trials. -/
def firstTrial (T : ℕ → ℤ) (B : ℤ) (r t : ℕ)
    (hit : ∃ j : ℕ, 12*(8*(t:ℤ)) ≤ T (trial r j) - B*trial r j) : ℕ :=
  Nat.find hit

end Triples
-- END SHARED DEFINITIONS

open Triples
open scoped Classical

namespace TriplesChallenge

theorem zeroRows (U : Type) [Fintype U] (a f : U → ℤ) (t : ℤ)
    (R : U → U → Prop) (hr : Solution a t R) (hz : ∑ i, f i = 0)
    (h : ∀ i j k, a i + a j + a k = t → 0 ≤ f i + f j + f k) :
    ∀ i, row R f i = 0 := by
  sorry

theorem localCharge (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (u v w : Item I D)
    (he : value a B T z u + value a B T z v + value a B T z w = 3*T) :
    0 ≤ charge z u + charge z v + charge z w := by
  sorry

theorem aligned (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (hi : Function.Injective z) (i : D) (v w : Item I D)
    (he : value a B T z (first i) + value a B T z v + value a B T z w = 3*T)
    (hz : charge (I := I) z (first i) + charge z v + charge z w = 0) :
    (v = second i ∧ w = third i) ∨ (v = third i ∧ w = second i) := by
  sorry

theorem restriction (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (S : Item I D → Item I D → Prop) (hs : Solution (value a B T z) (3*T) S) :
    Solution a B (restrictToInput S) ∧ ∀ i j, ¬ S (base i) (Sum.inr j) := by
  sorry

theorem extension (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (R : I → I → Prop) (hr : Solution a B R) :
    Solution (value a B T z) (3*T) (extend R) := by
  sorry

theorem bijection (I D : Type) [Fintype I] [Fintype D]
    (a : I → ℤ) (B T : ℤ) (z : D → ℤ) (hi : Function.Injective z) :
    Set.BijOn (extend (D := D)) {R | Solution a B R}
      {S | Solution (value a B T z) (3*T) S} := by
  sorry

theorem total (I D : Type) [Fintype I] [Fintype D]
    (a : I → ℤ) (B T : ℤ) (z : D → ℤ) (r : ℕ)
    (hn : Fintype.card I = 3*r) (ht : ∑ i, a i = (r : ℤ)*B) :
    Fintype.card (Item I D) = 3*(r + Fintype.card D) ∧
    ∑ u, value a B T z u = ((r : ℤ) + Fintype.card D)*(3*T) := by
  sorry

theorem linear (I : Type) (a : I → ℤ) (B : ℤ) (r p : ℕ)
    (hr : 1 ≤ r) (hp : 2*B ≤ (p : ℤ))
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ B) (hi : Function.Injective a) :
    Function.Injective (coord p) ∧
    Function.Injective (value a B (28*(r+p : ℤ)) (coord p)) ∧
    ∀ u, 21*(r+p : ℤ) < value a B (28*(r+p : ℤ)) (coord p) u ∧
      value a B (28*(r+p : ℤ)) (coord p) u < 42*(r+p : ℤ) := by
  sorry

theorem repetition (I D : Type) (a : I → ℤ) (B r : ℤ)
    (hr : 1 ≤ r) (hB : 0 ≤ B) (ha : ∀ i, 0 ≤ a i ∧ 2*a i ≤ B) :
    (∀ u, 21*(r+B) < value a B (28*(r+B)) (fun _ : D => 0) u ∧
      value a B (28*(r+B)) (fun _ : D => 0) u < 42*(r+B)) ∧
    ((∃ S, Solution (value a B (28*(r+B)) (fun _ : D => 0)) (84*(r+B)) S) ↔
      ∃ R, Solution a B R) := by
  sorry

theorem filler (p : ℕ) (c : ℤ) (hp : p % 2 = 1) :
    Function.Injective (centred p c) ∧
    (∑ i, centred p c i) = (p : ℤ)*(3*c) ∧ Nonempty (Parts (centred p c) (3*c)) := by
  sorry

theorem meanBound (V : Type) [Fintype V] (a : V → ℤ) (m : ℕ) (T : ℤ)
    (hm : 0 < m) (h : ValidList a m T) :
    6*(T/4+1) + 9*(m : ℤ) - 3 ≤ 2*T := by
  sorry

theorem endpoint (m : ℕ) (hm : 0 < m) :
    (∀ (V : Type) [Fintype V] (a : V → ℤ), ValidList a m (18*m) →
      m % 2 = 1 ∧ (∃ e : V ≃ Fin (3*m), ∀ i, a i = centred m (6*m) (e i)) ∧
      Nonempty (Parts a (18*m))) ∧
    (m % 2 = 1 → ValidList (centred m (6*m)) m (18*m) ∧
      Nonempty (Parts (centred m (6*m)) (18*m))) := by
  sorry

theorem middle (p : ℕ) (T D : ℤ) (hD : 0 ≤ D)
    (hT : 18*(p : ℤ) + 6 + 12*D ≤ T + 3*(T%4)) :
    let f := bands p T D
    ValidList f p T ∧ (∀ i, T/4 + D < f i ∧ f i < T - 2*(T/4) - D) ∧
      Solution f T (extend (fun _ _ : Empty => False)) := by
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

theorem separation (I D : Type) (f : I → ℤ) (T t : ℤ) (x y z : D → ℤ)
    (h : Separated f T t x y z) (i : D) (v w : Item I D) :
    shell f T x y z (third i) + shell f T x y z v + shell f T x y z w = T ↔
      ∃ j k, x j + y k = z i ∧
        ((v = first j ∧ w = second k) ∨ (w = first j ∧ v = second k)) := by
  sorry

theorem factor (I D : Type) [Fintype I] [Fintype D] (f : I → ℤ) (T t : ℤ)
    (x y z : D → ℤ) (h : Separated f T t x y z) :
    Nonempty (Parts (shell f T x y z) T ≃ Pairings x y z × Parts f T) ∧
    Nat.card (Parts (shell f T x y z) T) =
      Nat.card (Pairings x y z) * Nat.card (Parts f T) := by
  sorry

theorem normal (s : ℕ) :
    Nat.card (Pairings (index s) (index s) (fun i => 2*index s i)) = 1 := by
  sorry

theorem sharp (r t m : ℕ) (T : ℤ) (a b c : Fin r → ℤ) (h : Source a b c t)
    (hm : r < m) (hT : 18*((m-r : ℕ) : ℤ) + 6 + 12*(8*t) ≤ T + 3*(T%4)) :
    Sharp a b c t m T := by
  sorry

theorem forced (p : ℕ) (T D : ℤ) (hD : 0 ≤ D)
    (hT : 24*(p : ℤ) + 12*D ≤ T + 3*(T%4)) :
    let f := padding p T D
    ValidList f p T ∧ (∀ i, T/4 + D < f i ∧ f i < T - 2*(T/4) - D) ∧
      Solution f T (extend (fun _ _ : Empty => False)) ∧
      Nat.card (Parts f T) = 1 := by
  sorry

theorem direct (r t m : ℕ) (T : ℤ) (a b c : Fin r → ℤ) (h : Source a b c t)
    (hm : r < m) (hT : 24*((m-r : ℕ) : ℤ) + 12*(8*t) ≤ T + 3*(T%4)) :
    Direct a b c t m T := by
  sorry

theorem tags (r t : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t) :
    let A := tagged a b c
    let B := 8*(t : ℤ)
    Function.Injective A ∧ (∀ i, 0 ≤ A i ∧ A i ≤ B) ∧
    Fintype.card (Item Empty (Fin r)) = 3*r ∧ (∑ i, A i) = (r : ℤ)*B ∧
    Nonempty (Parts A B ≃ Pairings a b (fun i => (t : ℤ) - c i)) := by
  sorry

theorem multiplicity (I D : Type) [Fintype I] [Fintype D] (a : I → ℤ) (B T : ℤ) :
    let A := value a B T (fun _ : D => 0)
    Nonempty (Parts A (3*T) ≃ (Equiv.Perm D × Equiv.Perm D) × Parts a B) ∧
    Nat.card (Parts A (3*T)) = (Fintype.card D).factorial ^ 2 * Nat.card (Parts a B) := by
  sorry

theorem parsimonious (r t : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t) :
    let p := 16*t+84
    let m := r+p
    let A := value (tagged a b c) (8*t) (28*m) (coord p)
    84*m ≤ m^2 ∧ ValidList A m (84*m) ∧
      Nonempty (Parts A (84*m) ≃ Pairings a b (fun i => (t : ℤ) - c i)) := by
  sorry

theorem repeatedSource (r t h : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t) (hh : 1 ≤ h) :
    let T := 84*(r+32*t)
    let p := T^h-r
    let A := value (fun i => tagged a b c i + 8*t) (32*t) (28*(r+32*t)) (fun _ : Fin p => 0)
    let M := Pairings a b (fun i => (t : ℤ) - c i)
    Fintype.card (Item (Item Empty (Fin r)) (Fin p)) = 3*T^h ∧
      (∀ i, (T : ℤ) < 4*A i ∧ 2*A i < T) ∧ (∑ i, A i) = ((T^h : ℕ) : ℤ)*T ∧
      Nat.card (Parts A T) = p.factorial ^ 2 * Nat.card M ∧
      (Nonempty (Parts A T) ↔ Nonempty M) := by
  sorry

theorem sourceFallback :
    let a := fun i : Fin 2 => if i = 0 then (1:ℤ) else 2
    let b := fun i : Fin 2 => if i = 0 then (3:ℤ) else 4
    let c := fun i : Fin 2 => if i = 0 then (5:ℤ) else 9
    let p := fun _ : Fin 1 => (1:ℤ)
    let q := fun _ : Fin 1 => (2:ℤ)
    let s := fun _ : Fin 1 => (3:ℤ)
    Source a b c 12 ∧ IsEmpty (Pairings a b (fun i => 12-c i)) ∧
      Source p q s 6 ∧ Nonempty (Unique (Pairings p q (fun i => 6-s i))) := by
  sorry

theorem rationalOrder (r t u v : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t)
    (hv : 0 < v) (hu : 18*v < u) :
    let m := 12*v*(8*t)
    let T : ℤ := 12*(u:ℤ)*(8*t)
    r < m ∧ (v:ℤ)*T = (u:ℤ)*m ∧ Sharp a b c t m T ∧
      (24*v < u → Direct a b c t m T) := by
  sorry

theorem prescribedOrder (T : ℕ → ℤ) (B : ℤ) (δ : ℝ) (hδ : 0 < δ)
    (hT : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (B:ℝ)*m + (m:ℝ)^δ ≤ (T m:ℝ)) :
    (∀ r t : ℕ, ∃ j : ℕ, 12*(8*(t:ℤ)) ≤ T (trial r j) - B*trial r j) ∧
    ∃ K h : ℕ, 0 < K ∧ 0 < h ∧ ∀ (r t : ℕ) (a b c : Fin r → ℤ), Source a b c t →
      ∀ hit : ∃ j : ℕ, 12*(8*(t:ℤ)) ≤ T (trial r j) - B*trial r j,
      let j := firstTrial T B r t hit
      let m := trial r j
      r < m ∧ m ≤ K*(1+t)^h ∧ j ≤ Nat.log 2 m ∧
        12*(8*(t:ℤ)) ≤ T m - B*m ∧
        (∀ i : ℕ, i < j → T (trial r i) - B*trial r i < 12*(8*(t:ℤ))) ∧
        (B = 18 → Sharp a b c t m (T m)) ∧
        (B = 24 → Direct a b c t m (T m)) := by
  sorry

theorem subcriticalOrder (V : Type) [Fintype V] (a : V → ℤ) (m : ℕ) (T : ℤ)
    (hm : 0 < m) (hv : ValidList a m T) (c : ℝ) (hc : c < 18) (hT : (T:ℝ) = c*m) :
    (m:ℝ) ≤ 3/(18-c) := by
  sorry

end TriplesChallenge
