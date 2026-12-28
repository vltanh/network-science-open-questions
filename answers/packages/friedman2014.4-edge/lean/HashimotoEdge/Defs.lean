module

public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace HashimotoEdge

/-- Polynomial times a geometric progression in the rising binomial basis. -/
def term (a b : ℂ) (h n : ℕ) : ℂ := a * ((n+h).choose h : ℂ) * b^n

/-- A finite polyexponential expansion at error scale s. -/
def Fits (s : ℝ) (g : ℕ → ℂ) : Prop :=
  ∃ (I : Finset ℕ) (a b : ℕ → ℂ) (h : ℕ → ℕ) (e : ℕ → ℂ) (C : ℝ) (p : ℕ),
    0 ≤ C ∧ (∀ n : ℕ, ‖e n‖ ≤ C * (n+1:ℝ)^p * s^n) ∧
    ∀ n, g n = e n + ∑ i ∈ I, term (a i) (b i) (h i) n

/-- A common analytic continuation with nonzero scaled limits at reciprocal bases. -/
def Poles (s : ℝ) (g : ℕ → ℂ) (X : Set ℝ) : Prop :=
  ∃ (U : Set ℂ) (F : ℂ → ℂ), 0 ∈ U ∧ IsPreconnected U ∧ U ⊆ Metric.ball 0 (1/s) ∧
    AnalyticOnNhd ℂ F U ∧
    (∀ᶠ z in 𝓝 (0:ℂ), HasSum (fun n => g n * z^n) (F z)) ∧
    ∀ x ∈ X, 0 < x ∧ (x:ℂ)⁻¹ ∈ Metric.ball 0 (1/s) ∧
      ∃ (z : ℕ → ℂ) (m : ℂ), (∀ n, z n ∈ U) ∧ Tendsto z atTop (𝓝 ((x:ℂ)⁻¹)) ∧
        m ≠ 0 ∧ Tendsto (fun n => (1 - (x:ℂ) * z n) * F (z n)) atTop (𝓝 m)

def den (I : Finset ℕ) (b : ℕ → ℂ) (h : ℕ → ℕ) (z : ℂ) : ℂ :=
  ∏ i ∈ I, (1 - b i * z)^(h i + 1)

def num (I : Finset ℕ) (a b : ℕ → ℂ) (h : ℕ → ℕ) (z : ℂ) : ℂ :=
  ∑ i ∈ I, a i * den (I.erase i) b h z

/-- Points in X approach x from above. -/
def Across (X : Set ℝ) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y ∈ X, x < y ∧ y < x + ε

/-- A right neighborhood of x contains no larger point of B. -/
def Gap (B : Set ℝ) (x : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ B, x < y → x + ε ≤ y

/-- Candidate bases S at order n outside the spectrum B up to order n−1. -/
def fresh (B S : ℕ → Set ℝ) (n : ℕ) : Set ℝ := S n \ B (n-1)

/-- The base-dependent coefficient in the leading term. -/
def scale (D d q : ℝ) := (d-2)^2/(q*d*D)

/-- The odd part of the one-lap trace factor evaluated at the edge. -/
def oddFactor (q x : ℂ) := q*x/(q-x^2)

/-- Term in the absolutely convergent sum over odd lengths. -/
def oddTail (q : ℝ) (t : ℕ → ℝ) (n : ℕ) :=
  t (2*n+1)/(q^n * (q^(2*n+1)-1))

end HashimotoEdge
