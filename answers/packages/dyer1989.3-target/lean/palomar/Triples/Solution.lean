module

public import Triples.Reduction
public import Triples.Direct
public import Triples.Attainable

public section
open Finset
open Triples
open scoped Classical

namespace TriplesChallenge

theorem zeroRows (U : Type) [Fintype U] (a f : U → ℤ) (t : ℤ)
    (R : U → U → Prop) (hr : Solution a t R) (hz : ∑ i, f i = 0)
    (h : ∀ i j k, a i + a j + a k = t → 0 ≤ f i + f j + f k) :
    ∀ i, row R f i = 0 := by
  exact Triples.zeroRows U a f t R hr hz h

theorem localCharge (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (u v w : Item I D)
    (he : value a B T z u + value a B T z v + value a B T z w = 3*T) :
    0 ≤ charge z u + charge z v + charge z w := by
  exact Triples.localCharge I D a B T z u v w he

theorem aligned (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (hi : Function.Injective z) (i : D) (v w : Item I D)
    (he : value a B T z (first i) + value a B T z v + value a B T z w = 3*T)
    (hz : charge (I := I) z (first i) + charge z v + charge z w = 0) :
    (v = second i ∧ w = third i) ∨ (v = third i ∧ w = second i) := by
  exact Triples.aligned I D a B T z hi i v w he hz

theorem restriction (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (S : Item I D → Item I D → Prop) (hs : Solution (value a B T z) (3*T) S) :
    Solution a B (restrictToInput S) ∧ ∀ i j, ¬ S (base i) (Sum.inr j) := by
  exact Triples.restriction I D a B T z S hs

theorem extension (I D : Type) (a : I → ℤ) (B T : ℤ) (z : D → ℤ)
    (R : I → I → Prop) (hr : Solution a B R) :
    Solution (value a B T z) (3*T) (extend R) := by
  exact Triples.extension I D a B T z R hr

theorem bijection (I D : Type) [Fintype I] [Fintype D]
    (a : I → ℤ) (B T : ℤ) (z : D → ℤ) (hi : Function.Injective z) :
    Set.BijOn (extend (D := D)) {R | Solution a B R}
      {S | Solution (value a B T z) (3*T) S} := by
  exact Triples.bijection I D a B T z hi

theorem total (I D : Type) [Fintype I] [Fintype D]
    (a : I → ℤ) (B T : ℤ) (z : D → ℤ) (r : ℕ)
    (hn : Fintype.card I = 3*r) (ht : ∑ i, a i = (r : ℤ)*B) :
    Fintype.card (Item I D) = 3*(r + Fintype.card D) ∧
    ∑ u, value a B T z u = ((r : ℤ) + Fintype.card D)*(3*T) := by
  exact Triples.total I D a B T z r hn ht

theorem linear (I : Type) (a : I → ℤ) (B : ℤ) (r p : ℕ)
    (hr : 1 ≤ r) (hp : 2*B ≤ (p : ℤ))
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ B) (hi : Function.Injective a) :
    Function.Injective (coord p) ∧
    Function.Injective (value a B (28*(r+p : ℤ)) (coord p)) ∧
    ∀ u, 21*(r+p : ℤ) < value a B (28*(r+p : ℤ)) (coord p) u ∧
      value a B (28*(r+p : ℤ)) (coord p) u < 42*(r+p : ℤ) := by
  exact Triples.linear I a B r p hr hp ha hi

theorem repetition (I D : Type) (a : I → ℤ) (B r : ℤ)
    (hr : 1 ≤ r) (hB : 0 ≤ B) (ha : ∀ i, 0 ≤ a i ∧ 2*a i ≤ B) :
    (∀ u, 21*(r+B) < value a B (28*(r+B)) (fun _ : D => 0) u ∧
      value a B (28*(r+B)) (fun _ : D => 0) u < 42*(r+B)) ∧
    ((∃ S, Solution (value a B (28*(r+B)) (fun _ : D => 0)) (84*(r+B)) S) ↔
      ∃ R, Solution a B R) := by
  exact Triples.repetition I D a B r hr hB ha

theorem filler (p : ℕ) (c : ℤ) (hp : p % 2 = 1) :
    Function.Injective (centred p c) ∧
    (∑ i, centred p c i) = (p : ℤ)*(3*c) ∧ Nonempty (Parts (centred p c) (3*c)) := by
  exact Triples.filler p c hp

theorem targetFloor (V : Type) [Fintype V] (a : V → ℤ) (m : ℕ) (T : ℤ)
    (hm : 0 < m) (h : ValidList a m T) : 18*(m : ℤ)-6 < T := by
  exact Triples.targetFloor V a m T hm h

theorem endpoint (m : ℕ) (hm : 0 < m) :
    (∀ (V : Type) [Fintype V] (a : V → ℤ), ValidList a m (18*m) →
      m % 2 = 1 ∧ (∃ e : V ≃ Fin (3*m), ∀ i, a i = centred m (6*m) (e i)) ∧
      Nonempty (Parts a (18*m))) ∧
    (m % 2 = 1 → ValidList (centred m (6*m)) m (18*m) ∧
      Nonempty (Parts (centred m (6*m)) (18*m))) := by
  exact Triples.endpoint m hm

theorem separation (I D : Type) (f : I → ℤ) (q t : ℤ) (x y z : D → ℤ)
    (h : Separated f q t x y z) (i : D) (v w : Item I D) :
    shell f q x y z (third i) + shell f q x y z v + shell f q x y z w = 12*q ↔
      ∃ j k, x j + y k = z i ∧
        ((v = first j ∧ w = second k) ∨ (w = first j ∧ v = second k)) := by
  exact Triples.separation I D f q t x y z h i v w

theorem factor (I D : Type) [Fintype I] [Fintype D] (f : I → ℤ) (q t : ℤ)
    (x y z : D → ℤ) (h : Separated f q t x y z) :
    Nonempty (Parts (shell f q x y z) (12*q) ≃ Pairings x y z × Parts f (12*q)) ∧
    Nat.card (Parts (shell f q x y z) (12*q)) =
      Nat.card (Pairings x y z) * Nat.card (Parts f (12*q)) := by
  exact Triples.factor I D f q t x y z h

theorem normal (s : ℕ) :
    Nat.card (Pairings (index s) (index s) (fun i => 2*index s i)) = 1 := by
  exact Triples.normal s

theorem adjunction (r : ℕ) (x y z : Fin r → ℤ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    Nonempty (Pairings (slot (s := oddSize r) x) (slot y) (slot z) ≃ Pairings x y z) := by
  exact Triples.adjunction r x y z hx hy

theorem sharp (r t m q : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t)
    (hm : 8*t ≤ m) (he : m % 2 = 0) (hq : 3*m + 16*t ≤ 2*q) :
    Sharp a b c t m q := by
  exact Triples.sharp r t m q a b c h hm he hq

theorem power (r t h : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t) (hh : 1 ≤ h) :
    let D := 8*t
    let m := D^h
    let q := 3*m/2 + D
    0 < D ∧ D % 2 = 0 ∧ 12*q = 18*m + 12*D ∧ Sharp a b c t m q := by
  exact Triples.power r t h a b c hs hh

theorem slope (r t u v : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t)
    (hv : 0 < v) (hu : 18*v < u) :
    let D := 8*t
    let m := 12*v*D
    let q := u*D
    0 < m ∧ v*(12*q) = u*m ∧ Sharp a b c t m q := by
  exact Triples.slope r t u v a b c hs hv hu

theorem tags (r t : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t) :
    let A := tagged a b c
    let B := 8*(t : ℤ)
    Function.Injective A ∧ (∀ i, 0 ≤ A i ∧ A i ≤ B) ∧
    Fintype.card (Item Empty (Fin r)) = 3*r ∧ (∑ i, A i) = (r : ℤ)*B ∧
    Nonempty (Parts A B ≃ Pairings a b (fun i => (t : ℤ) - c i)) := by
  exact Triples.tags r t a b c h

theorem multiplicity (I D : Type) [Fintype I] [Fintype D] (a : I → ℤ) (B T : ℤ) :
    let A := value a B T (fun _ : D => 0)
    Nonempty (Parts A (3*T) ≃ (Equiv.Perm D × Equiv.Perm D) × Parts a B) ∧
    Nat.card (Parts A (3*T)) = (Fintype.card D).factorial ^ 2 * Nat.card (Parts a B) := by
  exact Triples.multiplicity I D a B T

theorem parsimonious (r t : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t) :
    let p := 16*t+84
    let m := r+p
    let A := value (tagged a b c) (8*t) (28*m) (coord p)
    84*m ≤ m^2 ∧ ValidList A m (84*m) ∧
      Nonempty (Parts A (84*m) ≃ Pairings a b (fun i => (t : ℤ) - c i)) := by
  exact Triples.parsimonious r t a b c h

theorem repeatedSource (r t h : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t) (hh : 1 ≤ h) :
    let T := 84*(r+32*t)
    let p := T^h-r
    let A := value (fun i => tagged a b c i + 8*t) (32*t) (28*(r+32*t)) (fun _ : Fin p => 0)
    let M := Pairings a b (fun i => (t : ℤ) - c i)
    Fintype.card (Item (Item Empty (Fin r)) (Fin p)) = 3*T^h ∧
      (∀ i, (T : ℤ) < 4*A i ∧ 2*A i < T) ∧ (∑ i, A i) = ((T^h : ℕ) : ℤ)*T ∧
      Nat.card (Parts A T) = p.factorial ^ 2 * Nat.card M ∧
      (Nonempty (Parts A T) ↔ Nonempty M) := by
  exact Triples.repeatedSource r t h a b c hs hh

theorem forced (p q D : ℕ) (hq : D + 2*p ≤ q) :
    let f := padding p q D
    let T := 12*(q : ℤ)
    ValidList f p T ∧ (∀ i, 3*(q : ℤ) + D < f i ∧ f i < 6*(q : ℤ) - D) ∧
      Solution f T (extend (fun _ _ : Empty => False)) ∧
      Nat.card (Parts f T) = 1 := by
  exact Triples.forced p q D hq

theorem direct (r t m q : ℕ) (a b c : Fin r → ℤ) (h : Source a b c t)
    (hm : r ≤ m) (hq : 2*(m-r) + 8*t ≤ q) :
    Direct a b c t m q := by
  exact Triples.direct r t m q a b c h hm hq

theorem directPower (r t h : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t) (hh : 1 ≤ h) :
    let D := 8*t
    let m := D^h
    let q := 2*m + D
    0 < D ∧ 12*q = 24*m + 12*D ∧ Direct a b c t m q := by
  exact Triples.directPower r t h a b c hs hh

theorem directSlope (r t u v : ℕ) (a b c : Fin r → ℤ) (hs : Source a b c t)
    (hv : 0 < v) (hu : 24*v < u) :
    let D := 8*t
    let m := 12*v*D
    let q := u*D
    0 < m ∧ v*(12*q) = u*m ∧ Direct a b c t m q := by
  exact Triples.directSlope r t u v a b c hs hv hu

theorem attainable (V : Type) [Fintype V] (m : ℕ) (T : ℤ)
    (hm : 0 < m) (hc : Fintype.card V = 3*m) :
    ((∃ a : V → ℤ, ValidList a m T) ↔ 18*(m : ℤ)+6 ≤ T+3*(T%4)) ∧
    ((∃ a : V → ℤ, ValidList a m T ∧ Nonempty (Parts a T)) ↔
      18*(m : ℤ)+6 ≤ T+3*(T%4)) := by
  exact Triples.attainable V m T hm hc

theorem minimumTarget (V : Type) [Fintype V] (m : ℕ) (hm : 0 < m)
    (hc : Fintype.card V = 3*m) :
    let T := 18*(m : ℤ) - (if m % 2 = 0 then 1 else 3)
    IsLeast {B : ℤ | ∃ a : V → ℤ, ValidList a m B} T ∧
      ∃ a : V → ℤ, ValidList a m T ∧ Nonempty (Parts a T) := by
  exact Triples.minimumTarget V m hm hc

end TriplesChallenge
