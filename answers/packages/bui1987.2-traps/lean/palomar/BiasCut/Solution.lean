module

public import BiasCut.Dynamics

public section
open Finset
open BiasCut
open scoped Classical

namespace BiasCutChallenge

theorem parity (d i j e : ℤ) (he : e ≤ 1)
    (hp : score (2*i-d) (2*j-d) e ≤ 0) :
    (2*i-d)+(2*j-d) ≤ 0 ∨ ((2*i-d)+(2*j-d) = 2 ∧ e = 1) := by
  exact BiasCut.parity d i j e he hp

theorem preserve {I : Type} (c c' : I → ℤ) (p : I → ℕ) (i : I) (a : ℤ)
    (h : lexBest c p i) (hi : c' i = c i - a) (hs : ∀ j, c j - a ≤ c' j) :
    lexBest c' p i := by
  exact BiasCut.preserve c c' p i a h hi hs

theorem lowerMax {I : Type} (f g : I → ℤ) (u v : ℤ) (hs : u+v = 2)
    (h : ∀ i, f i = u ∨ f i ≤ u-2) (hn : ∀ i, g i ≤ f i)
    (hd : ∀ i, f i = u → g i ≤ u-2) : ∀ i, g i + v ≤ 0 := by
  exact BiasCut.lowerMax f g u v hs h hn hd

theorem combine (u v x y e : ℤ) (hm : u+v ≤ 0)
    (hx : x ≤ u) (hy : y ≤ v) (he : 0 ≤ e) : score x y e ≤ 0 := by
  exact BiasCut.combine u v x y e hm hx hy he

theorem repack (a b c d : Bool) :
    ((if a != c then (1:ℤ) else 0) + (if b != d then 1 else 0)) ≥
    (if a != b then 1 else 0) + (if c != d then 1 else 0) - 2 := by
  exact BiasCut.repack a b c d

theorem sparseMargin (d u e t : ℤ) (hu : 0 < u) (hd : 32 ≤ d)
    (he : 16*e ≤ d*u) (ht : 4*t ≤ d*u) :
    3*u < d*u-4*e-2*t := by
  exact BiasCut.sparseMargin d u e t hu hd he ht

theorem bestPair (a b x y e f : ℤ) (he : e ≤ 1)
    (hf : 0 ≤ f) (hx : x ≤ a) (hy : y ≤ b)
    (hm : score a b e ≤ score x y f) :
    a-2 ≤ x ∧ b-2 ≤ y := by
  exact BiasCut.bestPair a b x y e f he hf hx hy hm

theorem barrier (x y n d : ℝ) (hn : 0 < n) :
    d*(x*(1-x/n) + y*(1-y/n)) =
    d*n/2 - d*(n-x-y)^2/(2*n) - d*(x-y)^2/(2*n) := by
  exact BiasCut.barrier x y n d hn

theorem scale (a e r : ℝ) (hr : 0 < r) :
    4*a*e ≤ (a+e*r)^2/r := by
  exact BiasCut.scale a e r hr

theorem margin (d a t s u v : ℝ)
    (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hs : -a/2+t ≤ s) (hu : d*(s-(a+t)/16) ≤ u)
    (hv : d*(s-(a+t)/16) ≤ v) :
    -9*d*a/4 ≤ 2*(u+v) := by
  exact BiasCut.margin d a t s u v ht hd hs hu hv

theorem dominate (d a x y u v : ℝ) (h : 8 ≤ d*a)
    (hm : -9*d*a/4 ≤ 2*(u+v)) (hg : x+2*u-2 ≤ y-2*v) :
    x-3*d*a ≤ y := by
  exact BiasCut.dominate d a x y u v h hm hg

theorem surplus {I : Type} (T G B E : Finset I) (p k z : ℕ)
    (hk : T.card = k) (hg : k+10*z < 2*G.card)
    (hb : 2*B.card+10*z < k) (he : E.card ≤ z)
    (hp : (G ∩ T).card ≤ p)
    (h : (G \ T).card > z → k ≤ p + (B ∪ E).card) :
    k + 2*z < 2*p := by
  exact BiasCut.surplus T G B E p k z hk hg hb he hp h

theorem amplify (p q k z : ℤ) (hp : k+2*z < 2*p)
    (hq : k+2*z < 2*q) : 2*z < net p q k := by
  exact BiasCut.amplify p q k z hp hq

theorem inward (a c g : ℤ) (ha : 0 < a) (hg : 0 < g) :
    energy (c-g) (a-1) < energy c a := by
  exact BiasCut.inward a c g ha hg

theorem outward (c g : ℤ) (hg : 0 < g) :
    energy (c-g) 1 < energy c 0 := by
  exact BiasCut.outward c g hg

theorem rebalance (a c d g : ℤ) (hd : 1 ≤ d) (ha : 2*d ≤ a)
    (hg : -d ≤ g) : energy (c-g) (a-1) < energy c a := by
  exact BiasCut.rebalance a c d g hd ha hg

end BiasCutChallenge
