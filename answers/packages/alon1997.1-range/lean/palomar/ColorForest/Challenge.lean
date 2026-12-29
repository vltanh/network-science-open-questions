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
namespace ColorForest

def wrong {C : Type} [DecidableEq C] (actual report : C) (w : ℕ) :=
  if report = actual then 0 else w

def joined {V J C : Type} (fixed : V → Prop) [DecidablePred fixed]
    (child : V → J) (a : V → C) (choice : J → V → C) (u : V) :=
  if fixed u then a u else choice (child u) u

end ColorForest
-- END SHARED DEFINITIONS

open ColorForest
open scoped Classical

namespace ColorForestChallenge

theorem thin (p q u : ℝ) (hp : 0 < p) (hu : 0 < u) :
    p * (u/p) * (q/u) = q := by sorry

theorem sumNorm {I : Type} (S : Finset I) (a b : I → ℝ)
    (k l : ℝ) (hk : ∑ i ∈ S, |a i| ≤ k)
    (hl : ∀ i ∈ S, |a i| ≤ l) (hb : ∀ i ∈ S, |b i| ≤ |a i|)
    (h : 0 ≤ l) : ∑ i ∈ S, (b i)^2 ≤ l*k := by sorry

theorem clipLoss (x : ℝ) : max (x-4) 0 ≤ x^2/16 := by sorry

theorem calibrate (m : ℝ) (h : |m-1| ≤ 1/4) :
    0 < 3/(100*m) ∧ 3/(100*m) ≤ 1/20 := by sorry

theorem rates (c a b : ℝ) :
    c*b + 2*c*(a+b/2) = 2*c*(a+b) := by sorry

theorem gapMass (x y u v r s : ℝ) :
    x*((v+s)^2 - s^2) + 2*y*((u+r)*(v+s) - r*s)
      = x*v*(v+2*s) + 2*y*(u*(v+s)+v*r) := by sorry

theorem warning (u v : ℝ) (hv : 0 ≤ v)
    (h : 1-u ≤ (291/100)*v) :
    2*(9/100)*(1-u) ≤ (53/100)*v := by sorry

theorem support {I C : Type} [DecidableEq C] (U : Finset I)
    (a b : C) (sigma label : I → C) (w cost : I → ℕ) (r : ℕ)
    (h : ∀ i ∈ U, sigma i ≠ a)
    (hs : ∀ i ∈ U, wrong (sigma i) (label i) (w i) ≤ cost i)
    (hr : b ≠ a → r ≤ ∑ i ∈ U, if label i = a then w i else 0) :
    wrong a b r ≤ ∑ i ∈ U, cost i := by sorry

theorem pairs {I : Type} (V : Finset I) (f : I → ℝ) (d : ℝ)
    (h : ∀ i ∈ V, 0 ≤ f i) (hs : ∑ i ∈ V, f i ≤ d) :
    (∑ i ∈ V, ∑ j ∈ V, f i*f j) ≤ d^2 := by sorry

theorem block (x y z : ℝ) (hx : 0 ≤ x) (hy : y ≤ 10^31*x^2)
    (hz : z ≥ 8286/10000 - 2*10^15*x) (hx' : x ≤ 1/10^45) :
    10^31*y ≤ (10^31*x)^2 ∧ y ≤ 1/10^45 ∧ z ≥ 8285/10000 := by sorry

theorem tailStep (c u : ℝ) (hc : 291/100 ≤ c)
    (hu : 0 ≤ u) (hv : u ≤ 9/100) :
    (2-u)*(3+c) + (2-u)*c/2000 < 2*(8285/10000)*(1-u)*c*(3+c) := by sorry

theorem pathProduct (x : ℝ) (h : x ≥ 82858/100000) :
    2*(291/100)*(1-x) ≤ 998/1000 := by sorry

theorem charge (k N : ℕ) (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 < r) (h : p*q*r ≤ 1) :
    (N:ℝ)*p^k*q^k ≤ N/r^k := by sorry

theorem residual {V : Type} (P : Finset (Finset V)) (A : Finset V)
    (h : ∀ p ∈ P, ∃ v ∈ p, v ∈ A) :
    ∀ p ∈ P, ¬ Disjoint p A := by sorry

theorem combine {V J C : Type} (fixed : V → Prop) [DecidablePred fixed]
    (child : V → J) (a : V → C) (choice : J → V → C) (E : V → V → Prop)
    (hsep : ∀ u v, E u v → ¬ fixed u → ¬ fixed v → child u = child v)
    (ha : ∀ u v, E u v → fixed u → fixed v → a u ≠ a v)
    (hh : ∀ j u, fixed u → choice j u = a u)
    (hc : ∀ j u v, E u v → (fixed u ∨ child u = j) →
      (fixed v ∨ child v = j) → choice j u ≠ choice j v) :
    ∀ u v, E u v → joined fixed child a choice u ≠ joined fixed child a choice v := by sorry

end ColorForestChallenge
