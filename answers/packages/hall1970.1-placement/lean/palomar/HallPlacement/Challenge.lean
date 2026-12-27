module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
open Finset

namespace HallPlacement

variable {V K : Type} [Fintype V] [Fintype K]

abbrev Array2 (V : Type) := V → V → ℝ

def pair (P Q : Array2 V) : ℝ := ∑ a, ∑ b, P a b * Q a b

def relabel (Q : Array2 V) (π : Equiv.Perm V) : Array2 V :=
  fun a b => Q (π a) (π b)

def tr (P : Array2 V) : ℝ := ∑ a, P a a

/-- Symmetry and idempotence, written in terms of inner products of rows. -/
structure Projection (P : Array2 V) : Prop where
  symm : ∀ a b, P a b = P b a
  rows : ∀ a b, ∑ x, P a x * P b x = P a b

/-- A row assignment and its outer assignment share the image of the marked vertex. -/
structure Dual (D : V → V → V → V → ℝ) (u v : V → V → V → ℝ) (r s : V → ℝ) : Prop where
  inner : ∀ a b x y, (x = a ↔ y = b) → D a b x y ≤ u a b x + v a b y
  outer : ∀ a b, (∑ x, u a b x) + (∑ y, v a b y) ≤ r a + s b

def entries (t : K → ℝ) (P Q : K → Array2 V) (a b x y : V) : ℝ :=
  ∑ k, t k * (P k a x * Q k b y)

def score (w : K → ℝ) (P Q : K → Array2 V) (π : Equiv.Perm V) : ℝ :=
  ∑ k, w k * pair (P k) (relabel (Q k) π)

def ceilingSum (w : K → ℝ) (P Q : K → Array2 V) : ℝ :=
  ∑ k, w k * min (tr (P k)) (tr (Q k))

/-- Twice the unordered placement cost, in terms of the site Gram matrix. -/
def twiceCost (C G : Array2 V) (π : Equiv.Perm V) : ℝ :=
  ∑ a, ∑ x, C a x * (G (π a) (π a) + G (π x) (π x) - 2 * G (π a) (π x))

end HallPlacement

open HallPlacement

namespace HallPlacementChallenge

variable {V K : Type} [Fintype V] [Fintype K]

theorem overlap {P Q : Array2 V} (hp : Projection P) (hq : Projection Q)
    (π : Equiv.Perm V) : pair P (relabel Q π) ≤ min (tr P) (tr Q) := by sorry

theorem dual_bound {D : V → V → V → V → ℝ} {u v : V → V → V → ℝ} {r s : V → ℝ}
    (cert : Dual D u v r s) (π : Equiv.Perm V) :
    (∑ a, ∑ x, D a (π a) x (π x)) ≤ (∑ a, r a) + ∑ b, s b := by sorry

theorem priced_certificate {P Q : K → Array2 V} {w t : K → ℝ}
    (hp : ∀ k, Projection (P k)) (hq : ∀ k, Projection (Q k))
    (ht : ∀ k, t k ≤ w k)
    {u v : V → V → V → ℝ} {r s : V → ℝ}
    {A : Array2 V} (h : V → ℝ) (ha : ∀ x, ∑ a, A a x = 0)
    (cert : Dual (fun a b x y => entries t P Q a b x y + A a x * h y) u v r s)
    (π : Equiv.Perm V) :
    ceilingSum t P Q - ((∑ a, r a) + ∑ b, s b) ≤ ceilingSum w P Q - score w P Q π := by sorry

theorem certificate {P Q : K → Array2 V} {w t : K → ℝ}
    (hp : ∀ k, Projection (P k)) (hq : ∀ k, Projection (Q k))
    (ht : ∀ k, t k ≤ w k)
    {u v : V → V → V → ℝ} {r s : V → ℝ}
    (cert : Dual (entries t P Q) u v r s) (π : Equiv.Perm V) :
    ceilingSum t P Q - ((∑ a, r a) + ∑ b, s b) ≤ ceilingSum w P Q - score w P Q π := by sorry

theorem energy {C L : Array2 V} (G : Array2 V) (π : Equiv.Perm V)
    (off : ∀ a x, a ≠ x → C a x = -L a x)
    (row : ∀ a, ∑ x, L a x = 0) (col : ∀ x, ∑ a, L a x = 0) :
    twiceCost C G π = 2 * pair L (relabel G π) := by sorry

omit [Fintype V] in
theorem product_expansion {I T : Type} [Fintype I] [Fintype T]
    (P : I → Array2 V) (Q : T → Array2 V) (α : I → ℝ) (β : T → ℝ)
    (a b x y : V) :
    entries (fun k : I × T => α k.1 * β k.2) (fun k => P k.1) (fun k => Q k.2)
      a b x y = (∑ i, α i * P i a x) * ∑ j, β j * Q j b y := by sorry

theorem placement_bound {P Q : K → Array2 V} {w t : K → ℝ} {L G J : Array2 V}
    {c : ℝ} (π : Equiv.Perm V)
    (hp : ∀ k, Projection (P k)) (hq : ∀ k, Projection (Q k))
    (ht : ∀ k, t k ≤ w k)
    (hj : ∀ a x, J (π a) (π x) = J a x)
    (he : ∀ a b x y, entries w P Q a b x y = (c * J a x - L a x) * G b y)
    {u v : V → V → V → ℝ} {r s : V → ℝ}
    (cert : Dual (entries t P Q) u v r s) :
    c * pair J G - ceilingSum w P Q + ceilingSum t P Q -
      ((∑ a, r a) + ∑ b, s b) ≤ pair L (relabel G π) := by sorry

end HallPlacementChallenge
