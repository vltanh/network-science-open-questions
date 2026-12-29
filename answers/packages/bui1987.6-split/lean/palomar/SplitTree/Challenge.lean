module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace SplitTree

def incidence (l r a b : Bool) : Prop :=
  (l = true → a = true) ∧ (r = true → b = false)

def charge (a b : Bool) : ℕ := if a && !b then 1 else 0

def bit (a : Bool) : ℝ := if a then 1 else 0

def hd {V : Type} (I : Finset V) (A B : V → Bool) : ℝ :=
  ∑ i ∈ I, |bit (A i) - bit (B i)|

def threshold (x : ℝ) : Bool := decide (1 ≤ 2*x)

def parity (m : ℕ) : ℤ := (-1)^m

end SplitTree
-- END SHARED DEFINITIONS

open SplitTree
open scoped Classical

namespace SplitTreeChallenge

theorem hyperMargin (d s t w e : ℤ)
    (hd : 3 ≤ d) (hs : 0 ≤ s) (ht : 2*t ≤ ((d+1)/2-1)*s)
    (hw : 10*w ≤ 11*s) (he : 2*e ≤ w) :
    s ≤ 3*(d*s-2*t-w-e) := by sorry

theorem graphMargin (d s t w : ℤ)
    (hd : 5 ≤ d) (hs : 0 ≤ s) (ht : 2*t ≤ ((d+1)/2-1)*s)
    (hw : 5*w ≤ 6*s) : s ≤ 2*(d*s-2*t-2*w) := by sorry

theorem gadget (l r : Bool) :
    incidence l r l (!r) ∧ charge l (!r) = (if l && r then 1 else 0) ∧
    ∀ a b, incidence l r a b → charge l (!r) ≤ charge a b := by sorry

theorem rounding (x : ℝ) (a : Bool) :
    |bit (threshold x) - bit a| ≤ 2 * |x - bit a| := by sorry

theorem row {V : Type} (I : Finset V) (x : V → ℝ) (A : V → Bool) :
    hd I (fun i => threshold (x i)) A ≤ 2 * ∑ i ∈ I, |x i - bit (A i)| := by sorry

theorem triangle {V : Type} (I : Finset V) (A X Y : V → Bool) :
    hd I A Y ≤ hd I A X + hd I X Y := by sorry

theorem refine {V : Type} (I : Finset V) (A X Y : V → Bool)
    (c d α ε : ℝ) (hα : 0 < α) (hε : α < ε)
    (hdist : 0 < hd I A X) (hm : c + ε * hd I A X ≤ d) :
    c + α * hd I A Y < d + α * hd I X Y := by sorry

theorem exclude {V : Type} (I : Finset V) (A X Y : V → Bool)
    (c d α s : ℝ) (hα : 0 < α) (hn : 0 ≤ d)
    (hs : s ≤ 2 * hd I A X) (hy : 8 * hd I A Y ≤ s)
    (hc : 4 * c < α * s) :
    c + α * hd I A Y < d + α * hd I X Y := by sorry

theorem evenFilter {V : Type} (I : Finset V) (t : V → ℕ) :
    (∑ S ∈ I.powerset, ∏ i ∈ S, parity (t i)) =
      if ∀ i ∈ I, Even (t i) then (2:ℤ)^I.card else 0 := by sorry

theorem squareCost {V : Type} (I : Finset V) (x : V → ℝ)
    (t D : ℝ) (h : (∑ i ∈ I, x i) = I.card*t - 2*D) :
    I.card*t^2 - 4*t*D ≤ ∑ i ∈ I, (x i)^2 := by sorry

theorem sibling (u v x y : ℝ) (hu : 0 < u)
    (hx : 99*u ≤ 100*x) (hy : 100*y ≤ 101*v) (hv : 2*v ≤ u) :
    y < x := by sorry

theorem block (u v x c t : ℝ)
    (hu : 0 < u) (hv : 2*v ≤ 3*u)
    (hx : 0 < x) (hx' : 5*x ≤ 3)
    (hc : 99*4*u*x*(1-x) ≤ 100*c) (ht : 100*t ≤ 101*v*x) :
    t < c := by sorry

theorem liftMargin (c t c' t' m z : ℤ)
    (h : c' - t' ≥ c - t + z - m) (hz : m < z)
    (hct : t ≤ c) : t' < c' := by sorry

end SplitTreeChallenge
