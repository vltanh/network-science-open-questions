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
namespace CoarseCut

def boundary (r p e : ℤ) : ℤ := 3*r + p - 2*e

def finish (E j h : ℤ) : ℤ := E + j - 2*h

def expected (E j n : ℝ) := E + j*(n-E)/(n+j)

def gain (x : ℤ) := 2*x - 3

def pairGain (x y e : ℤ) := gain x + gain y - 2*e

def cost (a h : ℤ) := 5*h + 4*a^2

end CoarseCut
-- END SHARED DEFINITIONS

open CoarseCut
open scoped Classical

namespace CoarseCutChallenge

theorem pathVariance (a b : ℝ) :
    ((a - (a+2*b)/3)^2 + 2*(b - (a+2*b)/3)^2)/3 = 2*(a-b)^2/9 := by sorry

theorem weightedBalance (A B x y k m q : ℤ)
    (hd : A - B = q) (hb : A - x + y + k = B - y + x + (m-k))
    (hk : 0 ≤ k) (hm : k ≤ m) :
    q-m ≤ 2*(x-y) ∧ 2*(x-y) ≤ q+m := by sorry

theorem incident {V E : Type} (H : Finset V) (F : Finset E)
    (touch : V → Finset E) (U : Finset E)
    (hc : F ⊆ U ∪ H.biUnion touch) (hd : ∀ i ∈ H, (touch i).card ≤ 4) :
    F.card ≤ U.card + 4*H.card := by sorry

theorem bounds (r p e z : ℤ) (hp : e ≤ 4*p+z) (hr : e ≤ r+z) :
    r+p ≤ boundary r p e + 2*z ∧ 3*r-7*p ≤ boundary r p e + 2*z := by sorry

theorem lower (x y q p c z : ℤ) (hy : 0 ≤ y)
    (hd : q-z ≤ 2*(x-y)) (h : x+y+p ≤ c+z) (h' : 3*(x+y)-7*p ≤ c+z) :
    5*q ≤ 8*c+13*z := by sorry

theorem comb (p : ℤ) :
    4*boundary (4*p+1) p (4*p) = 5*(4*p+1) + 7 := by sorry

theorem stable (x y q p a c z : ℤ) (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hd : q-z ≤ 2*(x-y)) (ha : 0 ≤ a) (ha' : a ≤ y)
    (h : x+y+p ≤ c+z) (h' : 3*(x+y)-7*p ≤ c+z) (hu : 8*c ≤ 5*q+8*z) :
    5*q - 32*z ≤ 8*(x+p-a) ∧ 8*(x+p-a) ≤ 5*q+32*z ∧
    8*(y+a) ≤ 32*z ∧ 4*p ≤ x+y+16*z ∧ x+y ≤ 4*p+16*z := by sorry

theorem meanRange (E j n : ℝ) (hj : 0 ≤ j) (hn : 0 < n)
    (hb : E ≤ n) : E ≤ expected E j n ∧ expected E j n ≤ n := by sorry

theorem adjust (x y h : ℤ) : finish (x+y) (x-y) h = 2*x-2*h := by sorry

theorem leaves (r p e v i h l z : ℤ)
    (hs : r+p = v) (hi : 2*e ≥ 2*v - l - i + h)
    (ho : 2*e ≤ 2*v + 2*z)
    (ht : h ≥ 2*p-z) (hc : 4*p ≥ r-z) (he : i ≤ z) (hz : 0 ≤ z) :
    2*v ≤ 5*l+22*z := by sorry

theorem growth (e r a z : ℤ)
    (hi : r-z+2*a ≤ e) (ho : e ≤ r+a+z) : a ≤ 2*z := by sorry

theorem startPass (t z k : ℤ) (ht : 0 < t) (hz : 0 ≤ z)
    (hk : 5*k < 2*t-10*z) : 0 < t-z-2*k ∧ 5*(k+z) < 2*t := by sorry

theorem improve (x y e : ℤ) (hx : 3 ≤ x) (hy : 2 ≤ y) (he : e = 0) :
    4 ≤ pairGain x y e := by sorry

theorem leafSwap (x y e u v f : ℤ)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (he : e = 0)
    (hu : u ≤ x) (hv : v ≤ y) (hf : 0 ≤ f)
    (hg : pairGain x y e ≤ pairGain u v f) :
    0 < pairGain u v f ∧ u = x ∧ v = y ∧ f = 0 := by sorry

theorem cold (a h j : ℤ) (ha : 0 ≤ a) (hb : a ≤ 2)
    (hj : j = -3 ∨ j = -1 ∨ j = 1 ∨ j = 3) :
    (cost (a+1) (h-j) < cost a h ↔ (a = 0 ∧ 0 < j) ∨ (a = 1 ∧ j = 3)) ∧
    (cost (a-1) (h-j) < cost a h ↔ (a ≤ 1 ∧ 0 < j) ∨ (a = 2 ∧ -1 ≤ j)) ∧
    cost (a+1) (h-j) ≠ cost a h ∧ cost (a-1) (h-j) ≠ cost a h := by sorry

end CoarseCutChallenge
