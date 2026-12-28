module

public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset Function
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace MarkedSkeleton

/-- Extra tree slot and signed list, each entry a nonempty decoration. -/
def toggle {α : Type*} : Option α × List α → Option α × List α
  | (none, []) => (none, [])
  | (none, a :: l) => (some a, l)
  | (some a, l) => (none, a :: l)

abbrev Series := PowerSeries ℚ

/-- Signed packet inventory, counting labels beyond the first. -/
def packet : Series := PowerSeries.mk fun j => (-1 : ℚ)^j / (j + 1 : ℚ)

/-- Sets of deleted loop cycles at a vertex. -/
def ghosts : Series :=
  PowerSeries.subst (PowerSeries.X * packet)
    (PowerSeries.rescale (-(1/2 : ℚ)) (PowerSeries.exp ℚ))

/-- Compensated multigraphs on a fixed simple support with n vertices and e pairs. -/
def active (n e : ℕ) : Series :=
  (PowerSeries.exp ℚ - 1)^e * (PowerSeries.rescale (1/2 : ℚ) (PowerSeries.exp ℚ))^n

/-- Decoration mass for excess r, active excess k−1 and q marks. -/
def mass (r k q : ℕ) : ℚ :=
  PowerSeries.coeff (r + 1 - k) (packet⁻¹ * packet^k * (packet * ghosts - 1)^q)

/-- The reciprocal coefficients with alternate signs. -/
def shifted (m : ℕ) : ℚ := (-1 : ℚ)^m * PowerSeries.coeff m packet⁻¹

abbrev Index := ℕ × ℕ × ℕ

/-- Regular marked skeleton indices (k,q,v), excluding unmarked trees and unicycles. -/
def regular (r : ℕ) : Finset Index :=
  ((range (r+2)) ×ˢ (range (r+2)) ×ˢ range (2*r+2)).filter fun x =>
    x.1 + x.2.1 ≤ r+1 ∧ (2 ≤ x.1 ∨ 0 < x.2.1) ∧
    0 < x.2.2 ∧ x.2.2 ≤ max 1 (2 * (x.1 + x.2.1) - 2)

def rooted (z : ℚ) : ℚ := z / (1+z)

/-- Marked skeleton sum with a separate term for the unmarked tree. -/
def assembled (r : ℕ) (A : Index → ℚ) (z : ℚ) : ℚ :=
  mass r 0 0 * (rooted z - (rooted z)^2 / 2) +
  ∑ x ∈ regular r, mass r x.1 x.2.1 * A x *
    ((rooted z)^x.2.2 / (1 - rooted z)^(x.2.2 + x.1 - 1))

open Polynomial in
/-- The numerator in the variable T/(1−T). -/
def numerator (r : ℕ) (A : Index → ℚ) : Polynomial ℚ :=
  C (mass r 0 0) * (X + C (1/2) * X^2) +
  ∑ x ∈ regular r, C (mass r x.1 x.2.1 * A x) * X^x.2.2 * (1+X)^(x.1 + 1)

end MarkedSkeleton
-- END SHARED DEFINITIONS
