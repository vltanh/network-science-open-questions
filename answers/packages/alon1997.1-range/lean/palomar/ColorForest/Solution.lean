module

public import ColorForest.Paths

public section
open Finset
open ColorForest
open scoped Classical

namespace ColorForestChallenge

theorem thin (p q u : ℝ) (hp : 0 < p) (hu : 0 < u) :
    p * (u/p) * (q/u) = q := by
  exact ColorForest.thin p q u hp hu

theorem sumNorm {I : Type} (S : Finset I) (a b : I → ℝ)
    (k l : ℝ) (hk : ∑ i ∈ S, |a i| ≤ k)
    (hl : ∀ i ∈ S, |a i| ≤ l) (hb : ∀ i ∈ S, |b i| ≤ |a i|)
    (h : 0 ≤ l) : ∑ i ∈ S, (b i)^2 ≤ l*k := by
  exact ColorForest.sumNorm S a b k l hk hl hb h

theorem clipLoss (x : ℝ) : max (x-4) 0 ≤ x^2/16 := by
  exact ColorForest.clipLoss x

theorem calibrate (m : ℝ) (h : |m-1| ≤ 1/4) :
    0 < 3/(100*m) ∧ 3/(100*m) ≤ 1/20 := by
  exact ColorForest.calibrate m h

theorem rates (c a b : ℝ) :
    c*b + 2*c*(a+b/2) = 2*c*(a+b) := by
  exact ColorForest.rates c a b

theorem gapMass (x y u v r s : ℝ) :
    x*((v+s)^2 - s^2) + 2*y*((u+r)*(v+s) - r*s)
      = x*v*(v+2*s) + 2*y*(u*(v+s)+v*r) := by
  exact ColorForest.gapMass x y u v r s

theorem warning (u v : ℝ) (hv : 0 ≤ v)
    (h : 1-u ≤ (291/100)*v) :
    2*(9/100)*(1-u) ≤ (53/100)*v := by
  exact ColorForest.warning u v hv h

theorem support {I C : Type} [DecidableEq C] (U : Finset I)
    (a b : C) (sigma label : I → C) (w cost : I → ℕ) (r : ℕ)
    (h : ∀ i ∈ U, sigma i ≠ a)
    (hs : ∀ i ∈ U, wrong (sigma i) (label i) (w i) ≤ cost i)
    (hr : b ≠ a → r ≤ ∑ i ∈ U, if label i = a then w i else 0) :
    wrong a b r ≤ ∑ i ∈ U, cost i := by
  exact ColorForest.support U a b sigma label w cost r h hs hr

theorem pairs {I : Type} (V : Finset I) (f : I → ℝ) (d : ℝ)
    (h : ∀ i ∈ V, 0 ≤ f i) (hs : ∑ i ∈ V, f i ≤ d) :
    (∑ i ∈ V, ∑ j ∈ V, f i*f j) ≤ d^2 := by
  exact ColorForest.pairs V f d h hs

theorem block (x y z : ℝ) (hx : 0 ≤ x) (hy : y ≤ 10^31*x^2)
    (hz : z ≥ 8286/10000 - 2*10^15*x) (hx' : x ≤ 1/10^45) :
    10^31*y ≤ (10^31*x)^2 ∧ y ≤ 1/10^45 ∧ z ≥ 8285/10000 := by
  exact ColorForest.block x y z hx hy hz hx'

theorem tailStep (c u : ℝ) (hc : 291/100 ≤ c)
    (hu : 0 ≤ u) (hv : u ≤ 9/100) :
    (2-u)*(3+c) + (2-u)*c/2000 < 2*(8285/10000)*(1-u)*c*(3+c) := by
  exact ColorForest.tailStep c u hc hu hv

theorem pathProduct (x : ℝ) (h : x ≥ 82858/100000) :
    2*(291/100)*(1-x) ≤ 998/1000 := by
  exact ColorForest.pathProduct x h

theorem charge (k N : ℕ) (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 < r) (h : p*q*r ≤ 1) :
    (N:ℝ)*p^k*q^k ≤ N/r^k := by
  exact ColorForest.charge k N p q r hp hq hr h

theorem residual {V : Type} (P : Finset (Finset V)) (A : Finset V)
    (h : ∀ p ∈ P, ∃ v ∈ p, v ∈ A) :
    ∀ p ∈ P, ¬ Disjoint p A := by
  exact ColorForest.residual P A h

theorem combine {V J C : Type} (fixed : V → Prop) [DecidablePred fixed]
    (child : V → J) (a : V → C) (choice : J → V → C) (E : V → V → Prop)
    (hsep : ∀ u v, E u v → ¬ fixed u → ¬ fixed v → child u = child v)
    (ha : ∀ u v, E u v → fixed u → fixed v → a u ≠ a v)
    (hh : ∀ j u, fixed u → choice j u = a u)
    (hc : ∀ j u v, E u v → (fixed u ∨ child u = j) →
      (fixed v ∨ child v = j) → choice j u ≠ choice j v) :
    ∀ u v, E u v → joined fixed child a choice u ≠ joined fixed child a choice v := by
  exact ColorForest.combine fixed child a choice E hsep ha hh hc

end ColorForestChallenge
