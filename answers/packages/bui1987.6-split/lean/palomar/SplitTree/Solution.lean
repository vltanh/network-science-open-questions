module

public import SplitTree.Tree

public section
open Finset
open SplitTree
open scoped Classical

namespace SplitTreeChallenge

theorem hyperMargin (d s t w e : ℤ)
    (hd : 3 ≤ d) (hs : 0 ≤ s) (ht : 2*t ≤ ((d+1)/2-1)*s)
    (hw : 10*w ≤ 11*s) (he : 2*e ≤ w) :
    s ≤ 3*(d*s-2*t-w-e) := by
  exact SplitTree.hyperMargin d s t w e hd hs ht hw he

theorem graphMargin (d s t w : ℤ)
    (hd : 5 ≤ d) (hs : 0 ≤ s) (ht : 2*t ≤ ((d+1)/2-1)*s)
    (hw : 5*w ≤ 6*s) : s ≤ 2*(d*s-2*t-2*w) := by
  exact SplitTree.graphMargin d s t w hd hs ht hw

theorem gadget (l r : Bool) :
    incidence l r l (!r) ∧ charge l (!r) = (if l && r then 1 else 0) ∧
    ∀ a b, incidence l r a b → charge l (!r) ≤ charge a b := by
  exact SplitTree.gadget l r

theorem rounding (x : ℝ) (a : Bool) :
    |bit (threshold x) - bit a| ≤ 2 * |x - bit a| := by
  exact SplitTree.rounding x a

theorem row {V : Type} (I : Finset V) (x : V → ℝ) (A : V → Bool) :
    hd I (fun i => threshold (x i)) A ≤ 2 * ∑ i ∈ I, |x i - bit (A i)| := by
  exact SplitTree.row I x A

theorem triangle {V : Type} (I : Finset V) (A X Y : V → Bool) :
    hd I A Y ≤ hd I A X + hd I X Y := by
  exact SplitTree.triangle I A X Y

theorem refine {V : Type} (I : Finset V) (A X Y : V → Bool)
    (c d α ε : ℝ) (hα : 0 < α) (hε : α < ε)
    (hdist : 0 < hd I A X) (hm : c + ε * hd I A X ≤ d) :
    c + α * hd I A Y < d + α * hd I X Y := by
  exact SplitTree.refine I A X Y c d α ε hα hε hdist hm

theorem exclude {V : Type} (I : Finset V) (A X Y : V → Bool)
    (c d α s : ℝ) (hα : 0 < α) (hn : 0 ≤ d)
    (hs : s ≤ 2 * hd I A X) (hy : 8 * hd I A Y ≤ s)
    (hc : 4 * c < α * s) :
    c + α * hd I A Y < d + α * hd I X Y := by
  exact SplitTree.exclude I A X Y c d α s hα hn hs hy hc

theorem evenFilter {V : Type} (I : Finset V) (t : V → ℕ) :
    (∑ S ∈ I.powerset, ∏ i ∈ S, parity (t i)) =
      if ∀ i ∈ I, Even (t i) then (2:ℤ)^I.card else 0 := by
  exact SplitTree.evenFilter I t

theorem squareCost {V : Type} (I : Finset V) (x : V → ℝ)
    (t D : ℝ) (h : (∑ i ∈ I, x i) = I.card*t - 2*D) :
    I.card*t^2 - 4*t*D ≤ ∑ i ∈ I, (x i)^2 := by
  exact SplitTree.squareCost I x t D h

theorem sibling (u v x y : ℝ) (hu : 0 < u)
    (hx : 99*u ≤ 100*x) (hy : 100*y ≤ 101*v) (hv : 2*v ≤ u) :
    y < x := by
  exact SplitTree.sibling u v x y hu hx hy hv

theorem block (u v x c t : ℝ)
    (hu : 0 < u) (hv : 2*v ≤ 3*u)
    (hx : 0 < x) (hx' : 5*x ≤ 3)
    (hc : 99*4*u*x*(1-x) ≤ 100*c) (ht : 100*t ≤ 101*v*x) :
    t < c := by
  exact SplitTree.block u v x c t hu hv hx hx' hc ht

theorem liftMargin (c t c' t' m z : ℤ)
    (h : c' - t' ≥ c - t + z - m) (hz : m < z)
    (hct : t ≤ c) : t' < c' := by
  exact SplitTree.liftMargin c t c' t' m z h hz hct

end SplitTreeChallenge
