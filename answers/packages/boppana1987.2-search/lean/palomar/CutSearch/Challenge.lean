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
namespace CutSearch

def estimate {I : Type} (Q : I → ℝ) (d r : I → I → ℝ) (t : ℝ) (x y : I) :=
  Q y - r x y + 4*t*d x y

def nearSet {I : Type} (V : Finset I) (Q : I → ℝ) (d : I → I → ℝ)
    (s : I) (t : ℝ) :=
  V.filter fun u => Q s - Q u ≤ 16*t*d s u

def farther {I : Type} (d : I → I → ℝ) (s x y : I) :=
  if d s x ≤ d s y then y else x

def signal (n a c : ℝ) := n*(a-c)^2/2

end CutSearch
-- END SHARED DEFINITIONS

open CutSearch
open scoped Classical

namespace CutSearchChallenge

theorem sandwich {I : Type} (Q : I → ℝ) (d r : I → I → ℝ) (t : ℝ)
    (x y : I) (h : |r x y| ≤ 4*t*d x y) :
    Q y ≤ estimate Q d r t x y ∧ estimate Q d r t x y ≤ Q y + 8*t*d x y := by sorry

theorem nodeWitness {I : Type} (Q : I → ℝ) (d r : I → I → ℝ) (t : ℝ)
    (s x y : I) (ht : 0 ≤ t) (h : |r x y| ≤ 4*t*d x y)
    (hq : Q y ≤ Q x) (hu : Q s ≤ estimate Q d r t x y)
    (hd : d x y ≤ d s x + d s y) :
    Q s - Q (farther d s x y) ≤ 16*t*d s (farther d s x y) := by sorry

theorem width {I J : Type} (V : Finset I) (P : Finset J)
    (Q : I → ℝ) (d r : I → I → ℝ) (t : ℝ) (s : I) (x y : J → I)
    (pref : I → J) (ht : 0 ≤ t)
    (hf : ∀ j ∈ P, x j ∈ V ∧ y j ∈ V ∧ pref (x j) = j ∧ pref (y j) = j)
    (hb : ∀ j ∈ P, |r (x j) (y j)| ≤ 4*t*d (x j) (y j))
    (hq : ∀ j ∈ P, Q (y j) ≤ Q (x j))
    (hu : ∀ j ∈ P, Q s ≤ estimate Q d r t (x j) (y j))
    (hd : ∀ j ∈ P, d (x j) (y j) ≤ d s (x j) + d s (y j)) :
    P.card ≤ (nearSet V Q d s t).card := by sorry

theorem weighted {G I : Type} (S : Finset G) (V : Finset I)
    (N : G → Finset I) (w : G → ℝ) (b : I → ℝ)
    (hs : ∀ g ∈ S, N g ⊆ V)
    (hb : ∀ i ∈ V, (∑ g ∈ S, if i ∈ N g then w g else 0) ≤ b i) :
    (∑ g ∈ S, w g * (N g).card) ≤ ∑ i ∈ V, b i := by sorry

theorem discrepancy (n p q a c : ℝ) (ha : a^2 = p*(1-q)) (hc : c^2 = q*(1-p)) :
    n*(p-q)/2 = n*(a-c)*(a+c)/2 := by sorry

theorem variances (p q a v : ℝ) (ha : a^2 = p*(1-q)) (hq : q ≤ v)
    (hp : v ≤ p) (hv : 0 ≤ v) (hf : v ≤ 1) : v*(1-v) ≤ a^2 := by sorry

theorem score (n a c : ℝ) (hn : 0 ≤ n) (hc : 0 ≤ c) (ha : c ≤ a) :
    signal n a c ≤ n*(a-c)*(a+c)/2 ∧
    signal n a c * (n*a^2) ≤ 2*(n*(a-c)*(a+c)/2)^2 := by sorry

theorem factor (p q a c u : ℝ) (ha : a^2 = p*(1-q)) (hc : c^2 = q*(1-p))
    (hu : 0 < u) :
    (1-p+p*u)*(1-q+q/u) = 1-(a-c)^2+(a*u-c)^2/u := by sorry

theorem clipped (a c u : ℝ) (hc : 0 ≤ c) (hu : 0 < u)
    (hv : u ≤ 1) (h : c ≤ a*u) : (a*u-c)^2/u ≤ u*(a-c)^2 := by sorry

theorem cutPairs (n k : ℝ) :
    2*(k/2)*(n/2-k/2) = k*(n-k)/2 := by sorry

theorem densityBound (p q a c : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ha : 0 ≤ a) (hac : a^2 = p*(1-q))
    (hcc : c^2 = q*(1-p)) (hc : 0 ≤ c) (hd : c ≤ a) :
    (p-q)^2 ≤ 4*p*(a-c)^2 := by sorry

theorem contract (e f t : ℝ) (ht : 0 < t) (hf : 0 ≤ f)
    (h : (t*f/4)^2 ≤ (t/50)^2*e*f) : 4*f ≤ e ∨ f = 0 := by sorry

theorem certificate {I : Type} (V : Finset I) (x y z ax ay az D : I → ℝ)
    (r a b : ℝ) (hab : b < a)
    (hx : ∀ i ∈ V, (x i)^2 = 1) (hy : ∀ i ∈ V, (y i)^2 = 1)
    (hs : ∀ i ∈ V, D i * x i = ax i)
    (hz : ∀ i ∈ V, y i = z i + r*x i)
    (hl : ∀ i ∈ V, ay i = az i + r*ax i)
    (hm : ∀ i ∈ V, a ≤ D i)
    (hsym : ∑ i ∈ V, x i * az i = ∑ i ∈ V, z i * ax i)
    (hb : ∑ i ∈ V, z i * az i ≤ b * ∑ i ∈ V, (z i)^2)
    (hp : 0 < ∑ i ∈ V, (z i)^2) :
    ∑ i ∈ V, y i * ay i < ∑ i ∈ V, x i * ax i := by sorry

end CutSearchChallenge
