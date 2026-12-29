module

public import TreeOrder.Profiles

public section
open Finset
open TreeOrder
open scoped Classical

namespace TreeOrderChallenge

theorem filling {I J : Type} [Fintype I] [Fintype J] (a b : I → ℝ) (c d : J → ℝ)
    (R : I → J → ℝ) (hR : ∀ i j, 0 ≤ R i j) (hr : ∀ i, ∑ j, R i j ≤ 1)
    (hm : ∀ j, ∑ i, a i * R i j ≤ c j) (hb : ∀ j, ∑ i, b i * R i j = d j)
    (he : ∑ i, a i = ∑ j, c j) (hp : 0 < ∑ i, a i * (1 - ∑ j, R i j)) :
    Garbles a b c d := by
  exact TreeOrder.filling a b c d R hR hr hm hb he hp

theorem testing {I J : Type} [Fintype I] [Fintype J] (a b : I → ℝ) (c d : J → ℝ)
    (p q : ℝ) (f : J → ℝ) (u : I → ℝ) (h : Garbles a b c d)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hu : ∀ i, 0 ≤ u i)
    (hpos : ∀ i, p*b i - q*a i ≤ u i) (hneg : ∀ i, -p*b i - q*a i ≤ 0) :
    ∑ j, (p*d j - q*c j) * f j ≤ ∑ i, u i := by
  exact TreeOrder.testing a b c d p q f u h hf hu hpos hneg

theorem necessary (x y w : ℝ) (hx : 0 < x) (hy : x^2 < y) (hw : y ≤ w)
    (ht : w < 1) (h : Forward x y w) :
    0 ≤ w^2 - y + x^2*(1 + y - 2*w) := by
  exact TreeOrder.necessary x y w hx hy hw ht h

theorem reverseImpossible (x y w : ℝ) (hx : 0 < x) (hy : x^2 < y) (hw : y ≤ w)
    (ht : w < 1) : ¬ Reverse x y w := by
  exact TreeOrder.reverseImpossible x y w hx hy hw ht

theorem simulation (x y w : ℝ) (hx : 0 < x) (hy : x^2 < y) (hw : y ≤ w)
    (ht : w < 1) (hs : y ≤ w^2) : Forward x y w := by
  exact TreeOrder.simulation x y w hx hy hw ht hs

theorem threshold (h a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b < h) :
    (∀ t : ℝ, 0 < t → t < 1 → Forward (t^h) (t^(2*(h-a))) (t^(2*(h-b)))) ↔
      h + a ≤ 2*b := by
  exact TreeOrder.threshold h a b ha hab hb

end TreeOrderChallenge
