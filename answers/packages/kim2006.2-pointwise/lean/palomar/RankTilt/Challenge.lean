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

open RankTilt
open scoped Classical

namespace RankTiltChallenge

theorem product {V I : Type} [Fintype V] (s : Finset I)
    (w : V → ℝ) (y : I → V → ℝ) (a : I → ℝ)
    (h : ∀ u ∈ s.powerset, ∑ v, w v * ∏ i ∈ u, y i v ≤ ∏ i ∈ u, a i) :
    ∑ v, w v * ∏ i ∈ s, (1 + y i v) ≤ ∏ i ∈ s, (1 + a i) := by sorry

theorem difference {V : Type} [Fintype V] (σ τ : Equiv.Perm V) (w F : V → ℝ)
    (hs : ∀ x, F (σ x) = -F x) (ht : ∀ x, F (τ x) = -F x) :
    ∑ x, F x * mixed σ τ w x = 4 * ∑ x, F x * w x := by sorry

theorem increment (x y : ℝ) (h : y ≤ x) :
    Real.exp x - Real.exp y ≤ Real.exp x * (x-y) := by sorry

theorem corners (x y z w : ℝ) (hy : y ≤ x) (hz : z ≤ x) (hw : w ≤ x) :
    |Real.exp x - Real.exp y - Real.exp z + Real.exp w| ≤
      Real.exp x * ((x-y)*(x-z) + |x-y-z+w|) := by sorry

theorem centered (p x y z : ℝ) :
    (p+x)*(p+y)*(p+z) =
      p^3 + p^2*(x+y+z) + p*(x*y+x*z+y*z) + x*y*z := by sorry

theorem cover {V : Type} (s : Finset V) (g : V → ℝ) (D R : ℝ)
    (hg : ∀ i ∈ s, 0 < g i) (hD : ∑ i ∈ s, g i ≤ D)
    (hR : ∑ i ∈ s, 1 / g i ≤ R) :
    (s.card : ℝ)^2 ≤ R * D := by sorry

theorem normalize {V : Type} [Fintype V] [Nonempty V] (w : V → ℝ) (u C : ℝ)
    (hu : 0 < u) (hC : 0 < C) (h : ∀ v, u ≤ w v ∧ w v ≤ C*u) (x : V) :
    1/C ≤ Fintype.card V * w x / (∑ i, w i) ∧ Fintype.card V * w x / (∑ i, w i) ≤ C := by sorry


theorem rankMoment {Ω I V : Type} [Fintype Ω] [Fintype I] [Fintype V] [Nonempty V]
    (label : Ω → I → V) (w : Ω → ℝ) (y : I → V → ℝ) (K : ℝ)
    (hk : 0 ≤ K) (hy : ∀ i v, 0 ≤ y i v)
    (h : ∀ (U : Finset I) (a : I → V), (∑ x ∈ assigned label U a, w x) ≤ K^U.card) :
    (∑ x, w x * ∏ i, (1 + y i (label x i))) ≤
      Real.exp (K * ∑ i, ∑ v, y i v) := by sorry

theorem assignmentBound {Ω I V : Type} [Fintype Ω] [Fintype I] [Fintype V]
    [Nonempty Ω] [Nonempty V] (D : Type) (label : Ω → I → V) (F : Ω → ℝ) (K : ℝ)
    (hk : 0 < K)
    (h : ∀ (U : Finset I), U.Nonempty → ∀ a : I → V,
      exchanges D label F K (assigned label U a) U.card)
    (b : ℝ) (hb : b ∈ Set.Icc (0:ℝ) 1) (U : Finset I) (a : I → V) :
    (∑ x ∈ assigned label U a, tilted F b x) ≤ K^U.card := by sorry

theorem centeredTests {I : Type} [Fintype I] (X : I → ℝ) (p : ℝ)
    (h : ∑ i, X i = (Fintype.card I : ℝ) * p) (e f : I) (z : ℝ) :
    (∑ i, ∑ j, (X e-X i)*(X f-X j)*z) =
      (Fintype.card I : ℝ)^2 * (X e-p)*(X f-p)*z := by sorry

theorem exponentialError (x y : ℝ) :
    |Real.exp y - Real.exp x - (y-x)*Real.exp x| ≤
      (y-x)^2 * (Real.exp y + Real.exp x) := by sorry

theorem mixedEstimate {Ω : Type} [Fintype Ω] [Nonempty Ω] (σ τ : Equiv.Perm Ω)
    (F B R : Ω → ℝ) (b : ℝ)
    (hs : ∀ x, B (σ x) = -B x) (ht : ∀ x, B (τ x) = -B x)
    (hr : ∀ x, R (σ x) = R x ∧ R (τ x) = R x)
    (h : ∀ x, |F (σ x) - F x| ≤ R x ∧ |F (τ x) - F x| ≤ R x ∧
      |F (σ (τ x)) - F x| ≤ R x) :
    |4 * mean F b B - b * mean F b (fun x => B x * mixed σ τ F x)| ≤
      6*b^2 * mean F b (fun x => |B x| * R x ^ 2) := by sorry

theorem integrateDrift {Ω : Type} [Fintype Ω] [Nonempty Ω] (F : Ω → ℝ) (L V ε : ℝ)
    (h : ∀ b ∈ Set.Ioo (0:ℝ) 1, |mean F b F - (L+b*V)| ≤ ε) :
    |Real.log ((∑ x, Real.exp (F x)) / (Fintype.card Ω : ℝ)) - (L + V/2)| ≤ ε := by sorry

theorem seriesDerivative (k : ℕ) (z : ℝ) :
    HasDerivAt (series k) (series (k+1) z) z := by sorry

theorem seriesBounds (z : ℝ) (hz : 0 ≤ z) :
    1 ≤ series 0 z ∧ Real.log (series 0 z) ≤ min z (2 * Real.sqrt z) := by sorry

theorem degreeMeanBounds (z : ℝ) (hz : 0 < z) :
    0 < degreeMean z ∧ degreeMean z ^ 2 < z ∧ z ≤ degreeMean z * (degreeMean z + 1) := by sorry

theorem criticalPoint :
    ∃! z : ℝ, 0 < z ∧ 3 * degreeMean z = 2 * Real.log (series 0 z) := by sorry

theorem variational (u : ℝ) (hu : 0 < u)
    (hc : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    0 < multiplier u ∧
    (∀ θ : ℝ, 0 < θ → ∃ z : ℝ, 0 < z ∧ rate θ z ≤ -2 * Real.log (multiplier u)) ∧
    (∀ z : ℝ, 0 < z → -2 * Real.log (multiplier u) ≤ rate (degreeMean u) z) := by sorry

theorem subcritical (u c : ℝ) (hu : 0 < u) (hc : 0 < c)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    c < multiplier u ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ θ : ℝ, 0 < θ →
      ∃ z : ℝ, 0 < z ∧ 2 * Real.log c + rate θ z ≤ -ε := by sorry

theorem supercritical (u c : ℝ) (hu : 0 < u) (hc : 0 < c)
    (h : 3 * degreeMean u = 2 * Real.log (series 0 u)) :
    multiplier u < c ↔ ∃ θ : ℝ, 0 < θ ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℝ, 0 < z →
      ε ≤ 2 * Real.log c + rate θ z := by sorry

end RankTiltChallenge
