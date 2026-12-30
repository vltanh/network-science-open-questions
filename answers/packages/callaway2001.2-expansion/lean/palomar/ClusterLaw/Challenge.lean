module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset Filter PowerSeries
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ClusterLaw

/-- The formal Euler derivative. -/
def euler (f : ℝ⟦X⟧) : ℝ⟦X⟧ := X * derivative f

/-- Equation (10) of Callaway et al. with parameter twice the edge probability. -/
def equation (a : ℝ) (f : ℝ⟦X⟧) : Prop :=
  f + C a * euler f = X + C a * euler f * f

/-- Probability of a birth at total k and height j. -/
def birth (a : ℝ) (k j : ℕ) : ℝ := j / ((j:ℝ) + a*k)

/-- Probability of a loss at total k and positive height j. -/
def loss (a : ℝ) (k j : ℕ) : ℝ := a*k / ((j:ℝ) + a*k)

/-- Starting just after a birth, lose height down to j and then give birth. -/
def step (a : ℝ) (k i j : ℕ) : ℝ :=
  if 0 < j ∧ j ≤ i+1 then birth a k j * ∏ r ∈ Ico j (i+1), loss a k (r+1) else 0

/-- The transfer matrix at population k. -/
def matrix (a : ℝ) (n k : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  fun i j => step a k i j

/-- Chronological product through population k with room for heights up to n+1. -/
def transfer (a : ℝ) (n k : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) ℝ :=
  ((List.range k).map fun r => matrix a n (r+1)).prod

/-- Closed formula for the probability of a size k component at a uniform vertex. -/
def weight (a : ℝ) (k : ℕ) : ℝ := transfer a k k 0 1

/-- Generating function for finite components at a uniform vertex. -/
def law (a : ℝ) (z : ℂ) : ℂ := ∑' k, (weight a k : ℂ) * z^k

/-- Probability outside sizes one through n. -/
def tail (a : ℝ) (n : ℕ) : ℝ := 1 - ∑ k ∈ range (n+1), weight a k

end ClusterLaw
-- END SHARED DEFINITIONS

open ClusterLaw
open scoped Classical

namespace ClusterLawChallenge

theorem existence (a : ℝ) (ha : 0 ≤ a) : ∃ f, equation a f := by sorry

theorem flux (a : ℝ) (f : ℝ⟦X⟧) (hf : equation a f) (k j : ℕ) :
    (1 + a*(k+1:ℝ)/(j+1)) * coeff (k+1) (f^(j+1)) =
      coeff k (f^j) + a*(k+1:ℝ)/(j+2) * coeff (k+1) (f^(j+2)) := by sorry

theorem passage (a : ℝ) (ha : 0 ≤ a) (f : ℝ⟦X⟧) (hf : equation a f)
    (k N j : ℕ) (hk : k < N) (hj : j ≤ N) :
    (∑ i ∈ range N, coeff k (f^i) * step a (k+1) i j) = coeff (k+1) (f^j) := by sorry

theorem productLaw (a : ℝ) (ha : 0 ≤ a) (f : ℝ⟦X⟧) (hf : equation a f)
    (n k : ℕ) (hk : k ≤ n+1) (j : Fin (n+2)) :
    transfer a n k 0 j = coeff k (f^j.val) := by sorry

theorem solution (a : ℝ) (ha : 0 ≤ a) (f : ℝ⟦X⟧) :
    equation a f ↔ f = mk (weight a) := by sorry

theorem absorbed (a : ℝ) (ha : 0 ≤ a) (k : ℕ) :
    (∑ i : Fin (k+2), transfer a k k 0 i * ∏ r ∈ range (i.val+1), loss a (k+1) (r+1)) =
      a*(k+1:ℝ)*weight a (k+1) := by sorry

theorem balance (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    (∑ k ∈ range (n+1), a*k*weight a k) + (∑ i, transfer a n n 0 i) = 1 := by sorry

theorem moment (a : ℝ) (ha : 0 < a) :
    (∀ k, 0 ≤ weight a k) ∧ Summable (fun k : ℕ => (k:ℝ)*weight a k) ∧
      a * (∑' k : ℕ, (k:ℝ)*weight a k) ≤ 1 := by sorry

theorem truncation (a : ℝ) (ha : 0 < a) (N : ℕ) (hN : 0 < N) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖law a z - ∑ k ∈ range N, (weight a k : ℂ)*z^k‖ ≤ 1/(a*N) := by sorry

theorem differential (a : ℝ) (ha : 0 < a) (z : ℂ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (law a) z ∧
      law a z + a*z*(1-law a z)*deriv (law a) z = z := by sorry

theorem zeroParameter (z : ℂ) : law 0 z = z := by sorry

theorem renewal (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    tail a n = (if n = 0 then 1 else 0) +
      ∑ p ∈ antidiagonal n, (a*p.1*weight a p.1)*tail a p.2 := by sorry

theorem probability (a : ℝ) (ha : 0 < a) :
    (∀ n, 0 ≤ tail a n) ∧ Summable (weight a) ∧ (∑' n, weight a n) ≤ 1 := by sorry

theorem extinction (a : ℝ) (ha : 0 < a) :
    a * (∑' k : ℕ, (k:ℝ)*weight a k) =
      if a ≤ 1/4 then (1 - Real.sqrt (1-4*a))/2 else 1 := by sorry

end ClusterLawChallenge
