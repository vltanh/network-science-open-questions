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
