module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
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
namespace RankTilt

/-- Density difference for simultaneous swaps. -/
def mixed {V : Type} (σ τ : Equiv.Perm V) (w : V → ℝ) (x : V) : ℝ :=
  w x - w (σ x) - w (τ x) + w (σ (τ x))

/-- The finite exponential partition sum at inverse temperature b. -/
def partition {Ω : Type} [Fintype Ω] (F : Ω → ℝ) (b : ℝ) : ℝ :=
  ∑ x, Real.exp (b * F x)

/-- Law obtained by exponential reweighting of uniform orders. -/
def tilted {Ω : Type} [Fintype Ω] (F : Ω → ℝ) (b : ℝ) (x : Ω) : ℝ :=
  Real.exp (b * F x) / partition F b

/-- Mean of a statistic under the tilted law. -/
def mean {Ω : Type} [Fintype Ω] (F : Ω → ℝ) (b : ℝ) (g : Ω → ℝ) : ℝ :=
  ∑ x, tilted F b x * g x

/-- Orders whose labels agree with an assignment on the specified ranks. -/
def assigned {Ω I V : Type} [Fintype Ω] (label : Ω → I → V)
    (U : Finset I) (a : I → V) : Finset Ω :=
  univ.filter fun x => ∀ i ∈ U, label x i = a i

/-- A choice of displacements for each assigned order. Distinct images allow the
input to be recovered. The change of log likelihood is paid for by a constant and
a sum of nonnegative local charges on the image. -/
def exchanges {Ω I V : Type} [Fintype Ω] [Fintype I] [Fintype V]
    (D : Type) (label : Ω → I → V) (F : Ω → ℝ) (K : ℝ) (A : Finset Ω) (q : ℕ) : Prop :=
  ∃ (dest : Ω → Finset D) (move : Ω → D → Ω) (B C : ℝ) (y : I → V → ℝ),
    0 < B ∧ 0 ≤ C ∧ (∀ i v, 0 ≤ y i v) ∧
    (∀ x ∈ A, B ≤ ((dest x).card : ℝ)) ∧
    Set.InjOn (fun p : (Σ _x : Ω, D) => move p.1 p.2) ↑(A.sigma dest) ∧
    (∀ x ∈ A, ∀ d ∈ dest x, F x - F (move x d) ≤ C +
      ∑ i, Real.log (1 + y i (label (move x d) i))) ∧
    Real.exp (C + K * ∑ i, ∑ v, y i v) < B * K^q

/-- Exponential generating series for residual degrees, with a shift for derivatives. -/
def series (k : ℕ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, z^n / ((Nat.factorial n : ℝ) * Nat.factorial (n+k))

/-- Mean degree at a given positive parameter. -/
def degreeMean (z : ℝ) : ℝ := z * series 1 z / series 0 z

/-- Logarithmic contribution per residual edge before minimization in z. -/
def rate (θ z : ℝ) : ℝ :=
  3 * Real.log θ - 3 + 2 * Real.log 2 + 2 / θ * Real.log (series 0 z) - 2 * Real.log z

/-- Degree multiplier evaluated at a positive solution of the stationary equation. -/
def multiplier (z : ℝ) : ℝ :=
  z / (2 * degreeMean z * Real.sqrt (degreeMean z))

end RankTilt
-- END SHARED DEFINITIONS
