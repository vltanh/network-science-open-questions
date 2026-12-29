module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace EdgeOrders

/-- Point mass sum over an event. -/
def mass {V : Type} (p : V → ℝ) (A : Finset V) : ℝ := ∑ x ∈ A, p x

/-- Density difference for simultaneous swaps. -/
def mixed {V : Type} (σ τ : Equiv.Perm V) (w : V → ℝ) (x : V) : ℝ :=
  w x - w (σ x) - w (τ x) + w (σ (τ x))

end EdgeOrders
-- END SHARED DEFINITIONS

open EdgeOrders
open scoped Classical

namespace EdgeOrdersChallenge

theorem tangent (x z : ℝ) (hx : x < 1) (hz : z < 1) :
    -Real.log (1-z) + (x-z)/(1-z) ≤ -Real.log (1-x) := by sorry

theorem logAverage {V : Type} [Fintype V] (r x : V → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    (hx : ∀ i, 0 < x i) (ha : 0 < ∑ i, r i * x i) :
    ∑ i, r i * Real.log (x i) ≤ Real.log (∑ i, r i * x i) := by sorry

theorem expansion (p z x y : ℝ) :
    (1-p-z)*(p+x)*(p+y) =
      (1-p)*p^2 + ((1-p)*p*(x+y)-z*p^2)
        + (1-p)*x*y - p*z*(x+y) - z*x*y := by sorry

theorem absorption (R C L a : ℝ)
    (h : R^2 ≤ C*L + C*L*a*R^2) (ha : C*L*a ≤ 1/2) :
    R^2 ≤ 2*C*L := by sorry

theorem difference {V : Type} [Fintype V] (σ τ : Equiv.Perm V) (w F : V → ℝ)
    (hs : ∀ x, F (σ x) = -F x) (ht : ∀ x, F (τ x) = -F x) :
    ∑ x, F x * mixed σ τ w x = 4 * ∑ x, F x * w x := by sorry

theorem cross (k11 k12 k21 k22 u v w : ℝ) :
    let h := k11 + u + v + w
    let h₁ := k21 + v + w
    let h₂ := k12 + u + w
    let h₃ := k22 + w
    h - h₁ - h₂ + h₃ = k11 - k12 - k21 + k22 := by sorry

theorem constantMatch (n d : ℝ) (hn : 0 < n) (hd : 0 < d) :
    let m := n*d/2
    let a := (d-1)/m
    let W := m*(d-1)
    d^2/(12*n) - a^2*W/24 = (3*d^2-3*d+1)/(12*n*d) := by sorry

theorem success {V : Type} [Fintype V] (p q : V → ℝ) (c : ℝ)
    (hq : mass q univ = 1) (h : ∀ x, c*q x ≤ p x) :
    c ≤ mass p univ := by sorry

theorem restart {V : Type} [Fintype V] (p q : V → ℝ) (c : ℝ)
    (hc : 0 < c) (hq : mass q univ = 1) (hp : mass p univ ≤ 1)
    (hn : ∀ x, 0 ≤ q x) (h : ∀ x, c*q x ≤ p x)
    (A : Finset V) : |mass p A / mass p univ - mass q A| ≤ 1-c := by sorry

end EdgeOrdersChallenge
