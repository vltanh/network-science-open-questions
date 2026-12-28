module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FunProp

/-!
# Continued fractions for connected multigraphs

The formal claims concern the integral fraction for a solution of the
pantograph equation, formal truncation, error bounds for finite measures
with matching moments, the factorial lower bound for a unit submass, and the height cut of
the discrete Taylor fraction at the critical point.
The interpretation by multigraphs, the spectral representations and the
analytic summation argument belong to the manuscript.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ExcessFraction

/-- The deformed exponential quotient at a pair of parameters. -/
def ratio (f : ℝ → ℝ) (q x : ℝ) (p : ℝ × ℝ) :=
  f ((q*p.1 + p.2)*x) / f ((p.1 + p.2)*x)

/-- Integral over all possible next parameters. -/
def branch (q : ℝ) (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  ∫ u in 0..p.1, h (p.2 + q*u, q*(p.1-u))

/-- The transition for an ordinary Stieltjes fraction. -/
def scalar (a : ℕ → ℝ) (h : ℕ → ℝ) (i : ℕ) := a (i+1) * h (i+1)

/-- Coefficients of the formal reciprocal of 1 minus z times the series v. -/
def reciprocal (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => ∑ i ∈ range (n+1), v i * reciprocal v (n-i)
termination_by n => n
decreasing_by omega

/-- Coefficients at depth d with constant terminal series one. -/
def cut {X : Type} (K : (X → ℝ) → X → ℝ) : ℕ → ℕ → X → ℝ
  | 0, n, _ => if n = 0 then 1 else 0
  | d+1, n, x => reciprocal (fun i => K (cut K d i) x) n

/-- Generalized Fejér sum using a pair of real coordinates. -/
def pair (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | n+1 => let p := pair x n
           (Real.sqrt x * p.1 - (1-x)*p.2, p.1 + Real.sqrt x * p.2)

/-- The residual at order m before division by m squared. -/
def residual (m : ℕ) (x : ℝ) := ((pair x m).2)^2

/-- The polynomial used to match moments at the endpoint. -/
def test (m : ℕ) (x : ℝ) := ((m:ℝ)^2 - residual m x) / (1-x)

/-- Finite positive measure on the half-open unit interval. -/
structure Rule (ι : Type) where
  x : ι → ℝ
  w : ι → ℝ
  lo : ∀ i, 0 ≤ x i
  hi : ∀ i, x i < 1
  pos : ∀ i, 0 ≤ w i

/-- Resolvent of a finite rule. -/
def value {ι : Type} [Fintype ι] (a : Rule ι) (s : ℝ) :=
  ∑ i, a.w i / (1-s*a.x i)

def agree {ι κ : Type} [Fintype ι] [Fintype κ] (a : Rule ι) (b : Rule κ) (n : ℕ) :=
  ∀ k ≤ n, (∑ i, a.w i * (a.x i)^k) = ∑ j, b.w j * (b.x j)^k

def shrink (m : ℕ) : ℝ := (m:ℝ)^2 / ((m:ℝ)^2 + 1)

/-- Height cut of the discrete fraction, scaled by the current argument. -/
def passage (q : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, y => y / (1 - y * ∑ i ∈ range (n+1),
      (∏ j ∈ range i, passage q (n-j) (q^(j+1)*y)) / (i+1).factorial)
termination_by n _ => n
decreasing_by omega

/-- Taylor weight at each order. -/
def weight (q x : ℝ) (k : ℕ) :=
  ((q-1)*x)^k * q^(k.choose 2) / k.factorial

end ExcessFraction
-- END SHARED DEFINITIONS

open ExcessFraction
open scoped Classical

namespace ExcessFractionChallenge

theorem quotient (f : ℝ → ℝ) (q x a b : ℝ) (hf : ∀ z, HasDerivAt f (f (q*z)) z)
    (h₀ : f ((a+b)*x) ≠ 0) (h₁ : f ((q*a+b)*x) ≠ 0) :
    ratio f q x (a,b) =
      1 / (1-(q-1)*x * branch q (ratio f q x) (a,b)) := by sorry

theorem point (f : ℝ → ℝ) (q t z : ℝ) (hf : ∀ x, HasDerivAt f (f (q*x)) x)
    (ht : 0 < t) (h₀ : f ((-z/t) * Real.exp (-t/2)) ≠ 0) :
    HasDerivAt (fun y => -t * Real.log (f ((-y/t) * Real.exp (-t/2))))
      (Real.exp (-t/2) * ratio f q ((-z/t)*Real.exp (-t/2)) (1,0)) z := by sorry

theorem stable {X : Type} (K : (X → ℝ) → X → ℝ) (d n : ℕ) (hd : n ≤ d) :
    cut K d n = cut K n n := by sorry

theorem expansion {X : Type} (K : (X → ℝ) → X → ℝ) (n : ℕ) (x : X) :
    cut K (n+1) (n+1) x =
      ∑ i ∈ range (n+1), K (cut K i i) x * cut K (n-i) (n-i) x := by sorry

theorem branchNonneg (q : ℝ) (hq : 0 ≤ q) (d n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ cut (branch q) d n (a,b) := by sorry

theorem scalarNonneg (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (d n i : ℕ) :
    0 ≤ cut (scalar a) d n i := by sorry

theorem fejer (m : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) :
    0 ≤ residual m x ∧ residual m x ≤ (m:ℝ)^2 ∧
    (1-x) * residual m x ≤ 1 := by sorry

theorem matching {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : Rule ι) (b : Rule κ) (n : ℕ) (h : agree a b n) :
    (∑ i, a.w i * test (n+2) (a.x i)) = ∑ i, b.w i * test (n+2) (b.x i) := by sorry

theorem comparison {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : Rule ι) (b : Rule κ) (n : ℕ) (h : agree a b n) :
    value a 1 - value b 1 ≤
      2 * (value a 1 - shrink (n+2) * value a (shrink (n+2))) := by sorry

theorem tree (T : ℝ) (ht : 0 ≤ T) (hu : T ≤ 1) :
    (1-T)^2 ≤ 2*(1-T*Real.exp (1-T)) := by sorry

theorem endpoint {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : Rule ι) (b : Rule κ) (n : ℕ) (h : agree a b n)
    (T : ℝ) (ht : 0 ≤ T) (hu : T ≤ 1) (he : T*Real.exp (1-T) = shrink (n+2))
    (hb : value a 1 - shrink (n+2) * value a (shrink (n+2)) ≤ Real.exp 1*(1-T)) :
    value a 1 - value b 1 ≤ 2 * Real.sqrt 2 * Real.exp 1 / (n+2:ℝ) := by sorry

theorem factorial {ι : Type} [Fintype ι] (r : ℕ) (z : ℝ) (w v : ι → ℝ)
    (hz : 0 ≤ z) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, w i = 1)
    (hm : ((r:ℝ)+1)*(r+2)/4 ≤ ∑ i, w i * v i) :
    (r.factorial:ℝ) * (z/4)^r ≤
      z^r * (∑ i, w i * (v i)^r) / r.factorial := by sorry

theorem discrete (f : ℝ → ℝ) (q x : ℝ) (hf : ∀ i : ℕ, f (q^i*x) ≠ 0)
    (ht : HasSum (fun k : ℕ => weight q x k * f (q^k*x)) (f (q*x))) :
    ratio f q x (1,0) = 1 / (1 - ∑' i : ℕ, weight q x (i+1) *
      ∏ j ∈ range i, ratio f q (q^(j+1)*x) (1,0)) := by sorry

theorem sharp (n : ℕ) :
    Real.exp 1 / (n+3:ℝ) ≤ Real.exp 1 * (1-passage 1 (n+1) (Real.exp 1)⁻¹) ∧
    Real.exp 1 * (1-passage 1 (n+1) (Real.exp 1)⁻¹) ≤ Real.exp 1 / (n+2:ℝ) := by sorry

end ExcessFractionChallenge
