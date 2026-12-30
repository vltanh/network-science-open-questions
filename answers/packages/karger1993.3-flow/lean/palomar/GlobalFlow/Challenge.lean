module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Exact flows across global minimum cuts

The quotient of the residual network has free reachability R.
Ordered capacities d are nonnegative and signed balances are integral.
Small mass on ordered pairs lacking a free path forces width at most two.
Clipping gives a bounded slack problem. A return along a comparable
pair gives independent children and splices their routings.
-/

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

open GlobalFlow
open scoped Classical

namespace GlobalFlowChallenge

variable {V : Type}

theorem bound (m n q k D : ℤ) (hm : 1 ≤ m) (hn : 2 ≤ n) (hq : 1 ≤ q)
    (hs : 16 * m^2 * (n+4) * (2*m+1) * q ≤ k) (hd : 0 < D) (hb : D ≤ m*q) :
    8 * (2*m * ((n+4) * ((2*m+1)*D))) ≤ k ∧
    n * ((2*m+1)*D) + 4*m*D + 2*D < (n+4) * ((2*m+1)*D) := by sorry

theorem width [Fintype V] (R : V → V → Prop)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (anti : ∀ x y, R x y → R y x → x = y)
    (d : V → V → ℤ) (pos : ∀ x y, 0 ≤ d x y) (zero : ∀ x, d x x = 0)
    (k : ℤ) (hk : 0 < k) (small : 8 * thin R d ≤ k)
    (deg : ∀ x, 2*k ≤ (∑ y, d x y) + ∑ y, d y x)
    (net : ∀ S, cut (rev d) S - cut d S ≤ 2*k)
    (A : Finset V) (free : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬R x y) :
    A.card ≤ 2 := by sorry

theorem clipped [Fintype V] (R : V → V → Prop) (d : V → V → ℤ)
    (pos : ∀ x y, 0 ≤ d x y) (b : V → ℤ) (D m : ℤ) (hd : 0 ≤ D)
    (balance : (∑ x, b x) = 0) (lo : ∀ X : Finset V, -D ≤ ∑ x ∈ X, b x)
    (hi : ∀ X : Finset V, (∑ x ∈ X, b x) ≤ D)
    (fit : ∀ X, (∑ x ∈ X, b x) ≤ cut d X)
    (mass : (∑ x, ∑ y, min D (d x y)) ≤ 2*m*D) :
    good R (fun x y => min D (d x y)) b univ ((2*m+1)*D) := by sorry

theorem split (R : V → V → Prop) (c : V → V → ℤ) (b : V → ℤ)
    (U A : Finset V) (u v : V) (M : ℤ)
    (ok : good R c b U M) (opt : pivot R c b U A u v) :
    good R c (left c b (U \ A) u (slack c b U A)) A M ∧
    good R c (right c b A v (slack c b U A)) (U \ A) M := by sorry

theorem combine (R : V → V → Prop) (c : V → V → ℤ) (b : V → ℤ)
    (U A : Finset V) (u v : V) (M : ℤ) (f g : V → V → ℤ)
    (pos : ∀ x y, 0 ≤ c x y) (ok : good R c b U M) (opt : pivot R c b U A u v)
    (lf : routes R c (left c b (U \ A) u (slack c b U A)) A M f)
    (rg : routes R c (right c b A v (slack c b U A)) (U \ A) M g) :
    routes R c b U M (splice c f g A u v (slack c b U A)) := by sorry

theorem construct (R : V → V → Prop)
    (trans : ∀ x y z, R x y → R y z → R x z)
    (anti : ∀ x y, R x y → R y x → x = y)
    (c : V → V → ℤ) (pos : ∀ x y, 0 ≤ c x y)
    (wide : ∀ A : Finset V, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬R x y) → A.card ≤ 2)
    (U : Finset V) (b : V → ℤ) (M : ℤ) (ok : good R c b U M) :
    ∃ f, routes R c b U M f := by sorry

end GlobalFlowChallenge
