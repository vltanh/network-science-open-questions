module
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace BondClusters

variable {E A D V : Type}

@[instance_reducible] def tie (e : V × V) := Relation.EqvGen.setoid (fun x y => x = e.1 ∧ y = e.2)

@[instance_reducible] def clusters (e : E → V × V) (w : E → Bool) :=
  Relation.EqvGen.setoid (fun x y => ∃ i, w i = true ∧ x = (e i).1 ∧ y = (e i).2)

def cross [Fintype E] (e : E → V × V) (a : Setoid V) :=
  (univ.filter fun i => ¬ a (e i).1 (e i).2).card

def mass [Fintype E] (p : ℝ) (w : E → Bool) :=
  ∏ i, if w i then p else 1-p

def joined [Fintype E] [SemilatticeSup A] [OrderBot A]
    (U : E → A) (w : E → Bool) :=
  univ.sup (fun i => if w i then U i else ⊥)

def cuts [Fintype E] [PartialOrder A] (U : E → A) (a : A) :=
  (univ.filter fun i => ¬ U i ≤ a).card

def law [Fintype E] [SemilatticeSup A] [OrderBot A]
    (p : ℝ) (U : E → A) (a : A) :=
  ∑ w, if joined U w = a then mass p w else 0

def mob [Fintype E] [PartialOrder A] [OrderBot A] [LocallyFiniteOrder A]
    (p : ℝ) (U : E → A) (a : A) :=
  ∑ b ∈ Icc ⊥ a, IncidenceAlgebra.mu ℝ b a * (1-p)^cuts U b

def sizeAt [Fintype V] (r : V) (a : Setoid V) :=
  (univ.filter fun j => a r j).card

def det3 (a b c d e f g h i : ℝ) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

def denom (p z : ℝ) :=
  1-4*p*z+p^5*(2-3*z)*z^2-p^6*(1-z)*z^2+
    p^4*z^2*(1+3*z)+p^2*z*(4+3*z)-p^3*z*(1+5*z+z^2)

def numer (p z : ℝ) := 1-2*p*z+p^3*(1-z)*z+p^2*z^2

end BondClusters
-- END SHARED DEFINITIONS

open BondClusters
open scoped Classical

namespace BondClustersChallenge

theorem normalized {E : Type} [Fintype E] (p : ℝ) :
    (∑ w : E → Bool, mass p w) = 1 := by sorry

theorem cumulative {E A : Type} [Fintype E] [SemilatticeSup A] [OrderBot A]
    (p : ℝ) (U : E → A) (a : A) :
    (∑ w, if joined U w ≤ a then mass p w else 0) = (1-p)^cuts U a := by sorry

theorem inversion {E A : Type} [Fintype E] [SemilatticeSup A] [OrderBot A]
    [LocallyFiniteOrder A] (p : ℝ) (U : E → A) (a : A) :
    law p U a = mob p U a := by sorry

theorem rooted {E V : Type} [Fintype E] [Fintype V] [Fintype (Setoid V)]
    [LocallyFiniteOrder (Setoid V)] (p : ℝ) (U : E → Setoid V) (r : V) (n : ℕ) :
    (∑ w, if sizeAt r (joined U w) = n then mass p w else 0) =
      ∑ a : Setoid V, if sizeAt r a = n then mob p U a else 0 := by sorry

theorem gapSum {E A D : Type} [Fintype E] [Fintype D] [Lattice A] [BoundedOrder A]
    [LocallyFiniteOrder A] (p : ℝ) (U : D → E → A) (boundary : D → ℕ) (n : ℕ) :
    (∑ d, ∑ _r : Fin n, (1-p)^boundary d * law p (U d) ⊤) =
      n * ∑ d, (1-p)^boundary d * mob p (U d) ⊤ := by sorry

theorem costs (k n e m : ℕ) (he : e ≤ k*n) (hm : m ≤ k) :
    2*k*(n+1) - 2*(e+m) = (2*k*n - 2*e) + (2*k - 2*m) := by sorry

theorem lineCut {D : Type} [Fintype D] (g : D → ℕ) (k : ℕ)
    (h : Fintype.card D * k < ∑ i, g i) : ∃ i, k < g i := by sorry

theorem exactCut {D : Type} [Fintype D] (g : D → ℕ) (k : ℕ)
    (he : (∑ i, g i) = Fintype.card D * k) (h : ∀ i, g i ≤ k) : ∀ i, g i = k := by sorry

theorem wrap (p : ℝ) (n b : ℕ) :
    (1-p)^b * (p^(n+1) + (n+1:ℝ) * p^n * (1-p)) -
      (n+1:ℝ) * p^n * (1-p)^(b+2) =
      (1 + (n+1:ℝ)*(1-p)) * p^(n+1) * (1-p)^b := by sorry

theorem cramer (p z : ℝ) :
    let q := 1-p
    let a := p*q^2*z
    det3 (1-a) (-a) (-q^3*z) (-a) (1-(1-q^2)*z) (-q^2*z) 0 (-p^2*z) (1-p*q*z) =
      denom p z ∧
    det3 1 (-a) (-q^3*z) 1 (1-(1-q^2)*z) (-q^2*z) 0 (-p^2*z) (1-p*q*z) = numer p z := by sorry

theorem pairCoeff (p : ℝ) :
    (1-p)^4 * ((-2*p+p^3) - (-4*p+4*p^2-p^3)) = 2*p*(1-p)^6 := by sorry

theorem tie_le {V : Type} (e : V × V) (a : Setoid V) :
    tie e ≤ a ↔ a e.1 e.2 := by sorry

theorem generated {V E : Type} [Fintype E] (e : E → V × V) (w : E → Bool) :
    joined (fun i => tie (e i)) w = clusters e w := by sorry

theorem graph {E V : Type} [Fintype E] [Fintype V] [Fintype (Setoid V)]
    [LocallyFiniteOrder (Setoid V)] (p : ℝ) (e : E → V × V) (r : V) (n : ℕ) :
    (∑ w, if sizeAt r (clusters e w) = n then mass p w else 0) =
      ∑ a : Setoid V, if sizeAt r a = n then
        ∑ b ∈ Icc ⊥ a, IncidenceAlgebra.mu ℝ b a * (1-p)^cross e b else 0 := by sorry

end BondClustersChallenge
