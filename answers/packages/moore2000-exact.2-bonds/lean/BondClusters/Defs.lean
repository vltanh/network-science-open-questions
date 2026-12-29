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
