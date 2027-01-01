module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

/-!
Aldous's entrance conditions characterize the law of ranked Brownian excursion lengths.
One positive marking rate suffices to recover the conditions. The terminal statements use
positive finite rows and the independent-edge law in `GraphArray`.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Entrance

def marked {V : Type} [Fintype V] (a : V → ℝ) (u : ℝ) :=
  univ.filter (fun i => a i ≤ u)

def work {V : Type} [Fintype V] (y a : V → ℝ) (u : ℝ) :=
  ∑ i ∈ marked a u, y i

def horizon {V : Type} [Fintype V] (y a : V → ℝ) (s q : ℝ) : ℕ → ℝ
  | 0 => s/q
  | n + 1 => (s + work y a (horizon y a s q n))/q

def drift {V : Type} [Fintype V] (y : V → ℝ) (q u : ℝ) :=
  (∑ i, y i * (1 - Real.exp (-(u*y i)))) - q*u

def size {V : Type} [Fintype V] (y : V → ℝ) :=
  ∑ i, y i * (min (y i) 1)^2

def squareSum (c : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, (c i)^2

def late {Ω : Type} (B : Ω → ℝ → ℝ) (M T : Ω → ℝ) : Set Ω :=
  {ω | T ω ≤ 1/2 ∧ ∃ e : ℝ, 0 < e ∧ ∀ u ∈ Set.Icc (0 : ℝ) (1/2), B ω u ≤ M ω - e}

open Filter Topology

/-- Probability of the selected subset with independent inclusion
probabilities 1 − exp(−r xᵢ). -/
def draw {I : Type} [Fintype I] (x : I → ℝ) (r : ℝ) (S : Finset I) : ℝ :=
  (∏ i ∈ S, (1 - Real.exp (-(r*x i)))) * ∏ i ∈ Sᶜ, Real.exp (-(r*x i))

def massEvent {I : Type} [Fintype I] (x : I → ℝ) (r : ℝ) (E : ℝ → Prop) : ℝ :=
  ∑ S : Finset I, if E (∑ i ∈ S, x i) then draw x r S else 0

/-- Moment generating function for the mass selected in a draw. -/
def trial {I : Type} [Fintype I] (x : I → ℝ) (r θ : ℝ) : ℝ :=
  ∏ i, ((1 - Real.exp (-(r*x i))) * Real.exp (θ*x i) + Real.exp (-(r*x i)))

def truncation {I : Type} [Fintype I] (x : I → ℝ) (v : ℝ) : ℝ :=
  ∑ i, x i * min (v^2*x i) 1

/-- The contribution of a compensated exponential clock to the upper exponent. -/
def penalty (c θ : ℝ) := c * (θ*c - 1 + Real.exp (-(θ*c)))

def jumpRate (c : ℕ → ℝ) (θ : ℝ) := ∑' i, penalty (c i) θ

/-- Gaussian small-time normalization at squared distance z. -/
def gaussianScale (z u : ℝ) := Real.sqrt u * Real.exp (-z/(2*u))

def normalizes (f : ℝ → ℝ) (z L : ℝ) : Prop :=
  Tendsto (fun u => f u / gaussianScale z u) (𝓝[>] 0) (𝓝 L)

/-- Early values lie uniformly below s. The full supremum passes s by
less than half the jump and the jump clock has rung by half time. -/
def lateCrossing {Ω : Type} (B : Ω → ℝ → ℝ) (M T : Ω → ℝ) (s d : ℝ) : Set Ω :=
  {ω | T ω ≤ 1/2 ∧ s < M ω ∧ M ω < s + d/2 ∧
    ∃ e : ℝ, 0 < e ∧ ∀ u ∈ Set.Icc (0 : ℝ) (1/2), B ω u ≤ s - e}

/-- The upper tail of the standard normal law. -/
def normalTail (x : ℝ) :=
  (Real.sqrt (2 * Real.pi))⁻¹ * ∫ y in Set.Ioi x, Real.exp (-(1/2:ℝ) * y^2)

/-- The reflection formula for upward crossing of h before time u
by Brownian motion with drift −a. -/
def reflected (a h u : ℝ) :=
  normalTail ((h+a*u)/Real.sqrt u) +
    Real.exp (-(2*a*h)) * normalTail ((h-a*u)/Real.sqrt u)

/-- Reflection density integrated over terminal positions in the unit interval
when the lower barrier is −s/2. -/
def reflectedStrip (s u : ℝ) :=
  (Real.sqrt (2 * Real.pi))⁻¹ / Real.sqrt u *
    ∫ y in Set.Ioc (0:ℝ) 1,
      Real.exp (-y^2/(2*u)) - Real.exp (-(y+s)^2/(2*u))

/-- Change of drift by u + |t| on the terminal strip. -/
def survivalTest (s t u : ℝ) :=
  Real.exp (-((u+|t|) + (u+|t|)^2*u/2)) * reflectedStrip s u

open MeasureTheory

/-- Power sum of a finite input row. -/
def moment {n : ℕ} (k : ℕ) (x : Fin n → ℝ) := ∑ i, (x i)^k

/-- Weights in decreasing order, extended by zeros. -/
def ranked {n : ℕ} (x : Fin n → ℝ) (i : ℕ) :=
  if h : i < n then x (Tuple.sortDesc x ⟨i,h⟩) else 0

/-- Largest weight, including zero for an empty row. -/
def largest {n : ℕ} (x : Fin n → ℝ) :=
  (insert (0:ℝ) (univ.image x)).max' (insert_nonempty _ _)

def exploration {n : ℕ} (x : Fin n → ℝ) (q : ℝ) (a : Fin n → ℝ) (u : ℝ) :=
  work (fun i => q*x i) a u - q*u

def stopTime {n : ℕ} (x : Fin n → ℝ) (q s : ℝ) (a : Fin n → ℝ) :=
  horizon (fun i => q*x i) a s q (n+1)

def crossing {n : ℕ} (x : Fin n → ℝ) (q : ℝ) (a : Fin n → ℝ) (u : ℝ) :=
  sSup ((fun w => -exploration x q a w) '' Set.Icc 0 u)

/-- No arrival occurs at a possible end of service. -/
def avoidsEnds {n : ℕ} (x : Fin n → ℝ) (q s : ℝ) (a : Fin n → ℝ) :=
  ∀ i (S : Finset (Fin n)), a i ≠ (s + ∑ j ∈ S, q*x j)/q

/-- Clock representation of the observed CDF and the uniform fluctuation estimate
on the time interval [1/2,2]. The clock space may depend on the row. -/
def ClockFacts {n : ℕ} (x : Fin n → ℝ) (q s K : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (a : Ω → Fin n → ℝ) (e : Ω → ℝ),
    Measurable (fun ω => stopTime x q s (a ω) - s/q) ∧
    (∀ u, μ.real {ω | stopTime x q s (a ω) - s/q ≤ u} = F u) ∧
    (∀ ω, avoidsEnds x q s (a ω)) ∧
    (∀ w : ℝ, 0 ≤ w → ∀ S, μ.real {ω | marked (a ω) w = S} = draw x (q*w) S) ∧
    (∀ ω u, u ∈ Set.Icc (1/2 : ℝ) 2 →
      |exploration x q (a ω) u - drift (fun i => q*x i) q u| ≤ e ω) ∧
    Integrable (fun ω => e ω ^ 2) μ ∧
    (∫ ω, e ω ^ 2 ∂μ) ≤ K * size (fun i => q*x i)

/-- Reflection bounds for a quadratic drift at the moving level s + δu. -/
def ReflectionBounds (s a δ : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ᶠ u : ℝ in 𝓝[>] 0,
    reflected a (s+δ*u) u ≤ F u ∧ F u ≤ reflected a (s+δ*u-u^2/2) u

/-- Estimates on the reference Brownian hitting CDF at a single level s. -/
structure BrownianFacts (s t : ℝ) (p : ℝ → ℝ) : Prop where
  continuousAt : ∀ u, 0 < u → ContinuousAt p u
  gap : p (1/2) < p 1
  survival : p 2 < 1
  terminal : ∀ u ∈ Set.Ioc (0:ℝ) 1,
    normalTail ((s+t*u-u^2/2) / Real.sqrt u) ≤ p u
  strip : ∀ᶠ u : ℝ in atTop, survivalTest s t u ≤ 1 - p u
  reflection : ReflectionBounds s t 0 p

def residualDrift {n : ℕ} (x : Fin n → ℝ) (q : ℝ) := q^2 * moment 2 x - q

def scaledCubic {n : ℕ} (x : Fin n → ℝ) (q : ℝ) := q^3 * moment 3 x

/-- A finite uniform bound on the exploration parameters from some row onward. -/
def ScaleBounded (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → ℝ) (q : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ᶠ n in atTop, |residualDrift (x n) (q n)| + scaledCubic (x n) (q n) ≤ M

def jumpCubic (c : ℕ → ℝ) := ∑' i, c i ^ 3

/-- Subsequence limits of the drift, cubic mass and all ordered weights.
The difference between b and the cubic mass of c is the Brownian variance. -/
structure Profile (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → ℝ) (q : ℕ → ℝ)
    (ρ : ℕ → ℕ) (τ b : ℝ) (c : ℕ → ℝ) : Prop where
  drift : Tendsto (fun k => residualDrift (x (ρ k)) (q (ρ k))) atTop (𝓝 τ)
  cubic : Tendsto (fun k => scaledCubic (x (ρ k)) (q (ρ k))) atTop (𝓝 b)
  weights : ∀ i, Tendsto (fun k => q (ρ k) * ranked (x (ρ k)) i) atTop (𝓝 (c i))
  nonneg : ∀ i, 0 ≤ c i
  sorted : Antitone c
  summable : Summable (fun i => c i ^ 3)
  bound : jumpCubic c ≤ b

/-- Strict and weak crossing comparisons for the finite CDF after the service shift.
The functions lo and hi represent the open and closed crossing probabilities. -/
def PassageBounds (q : ℕ → ℝ) (s : ℝ) (F : ℕ → ℝ → ℝ) (ρ : ℕ → ℕ)
    (lo hi : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u →
    (∀ v < lo u, ∀ᶠ k in atTop, v ≤ F (ρ k) (u - s / q (ρ k))) ∧
    (∀ v > hi u, ∀ᶠ k in atTop, F (ρ k) (u - s / q (ρ k)) ≤ v)

/-- Exponential maximal bound for the compensated prefix at threshold s−δ. -/
def prefixTest (s τ κ : ℝ) (c : ℕ → ℝ) (u θ δ : ℝ) (m : ℕ) :=
  let d := fun i : Fin m => c i.val
  Real.exp (-θ * (s - δ - |τ| * u - κ*u^2/2) + κ*θ^2*u/2) *
    (Real.exp (θ*u * ∑ i, (d i)^2) * trial d u (-θ))

/-- Portmanteau at every smaller level and Doob's bound for finite prefixes. -/
def PrefixFacts (s τ κ : ℝ) (c : ℕ → ℝ) (hi : ℝ → ℝ) : Prop :=
  ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ θ : ℝ, 0 < θ → ∀ δ : ℝ, 0 < δ →
    ∀ v < hi u, ∀ᶠ m in atTop, v ≤ prefixTest s τ κ c u θ δ m

/-- The residual jump sum after the first m clocks has the indicated mean
and variance bounds. Conditioning on no prefix arrival gives a terminal test. -/
def ResidualFacts (s τ : ℝ) (c : ℕ → ℝ) (lo : ℝ → ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (Z : ℕ → ℝ → Ω → ℝ), ∀ m, ∀ᶠ u : ℝ in 𝓝[>] 0,
    Integrable (Z m u) μ ∧ Integrable (fun ω => Z m u ω ^ 2) μ ∧
    -(u^2 * jumpCubic c / 2) ≤ (∫ ω, Z m u ω ∂μ) ∧
    (∫ ω, Z m u ω ∂μ) ≤ 0 ∧
    (∫ ω, Z m u ω ^ 2 ∂μ) - (∫ ω, Z m u ω ∂μ)^2 ≤ u * jumpCubic c ∧
    Real.exp (-(u * ∑ i ∈ range m, c i)) *
      (∫ ω, normalTail ((s + (τ-squareSum c m)*u - u^2/2 + Z m u ω)/Real.sqrt u) ∂μ)
        ≤ lo u

/-- Once the square sum C is finite, W bounds the effect of the increasing
jump process on crossing the Brownian levels s and s+εu. -/
def ShiftFacts (s τ C : ℝ) (c : ℕ → ℝ) (lo hi : ℝ → ℝ) : Prop :=
  ∃ (R : ℝ → ℝ) (H W : ℝ → ℝ → ℝ),
    ReflectionBounds s (τ-C) 0 R ∧
    (∀ ε : ℝ, 0 < ε → ReflectionBounds s (τ-C) ε (H ε)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ m, ∀ᶠ u : ℝ in 𝓝[>] 0,
      Real.exp (-(u * ∑ i ∈ range m, c i)) - (C-squareSum c m)/ε ≤ W ε u ∧ W ε u ≤ 1) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℝ in 𝓝[>] 0, W ε u * H ε u ≤ lo u) ∧
    (∀ᶠ u : ℝ in 𝓝[>] 0, hi u ≤ R u)

/-- Coupling of the reference and reduced suprema at time one. A positive
first limiting weight d gives positive mass to a late crossing. -/
def SupportFacts (s d p₁ h₁ : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (B R : Ω → ℝ → ℝ) (M N T : Ω → ℝ),
    (∀ ω, IsLUB (B ω '' Set.Icc 0 1) (M ω)) ∧
    (∀ ω u, u ∈ Set.Icc (0:ℝ) 1 → (if T ω ≤ u then d else 0) ≤ R ω u) ∧
    (∀ ω, IsLUB ((fun u => B ω u - R ω u) '' Set.Icc 0 1) (N ω)) ∧
    (0 < d → 0 < μ.real (lateCrossing B M T s d)) ∧ Measurable N ∧
    μ.real {ω | s ≤ M ω} = p₁ ∧ μ.real {ω | s ≤ N ω} = h₁

/-- Probability estimates for the strict and weak crossing laws of a limiting path.
Only the reference probability at time one enters the support condition. -/
structure PathFacts (s t p₁ τ κ : ℝ) (c : ℕ → ℝ) (lo hi : ℝ → ℝ) : Prop where
  prefixBound : PrefixFacts s τ κ c hi
  terminal : 0 < κ → ∀ ε : ℝ, 0 < ε → ∃ η : ℝ → ℝ,
    Tendsto η (𝓝[>] 0) (𝓝 1) ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, η u *
      normalTail ((s+ε+τ*u-κ*u^2/2) / Real.sqrt (κ*u)) ≤ lo u
  residual : κ = 1 → ResidualFacts s τ c lo
  shift : κ = 1 → ∀ C, IsLUB (Set.range (squareSum c)) C → ShiftFacts s τ C c lo hi
  support : κ = 1 → ∀ C, IsLUB (Set.range (squareSum c)) C → τ-C = t →
    SupportFacts s (c 0) p₁ (hi 1)

/-- The stochastic limit theorem is used along convergent profiles at one
fixed marking level. It supplies the open and closed crossing comparisons. -/
def LimitFacts (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → ℝ) (q : ℕ → ℝ)
    (s t p₁ : ℝ) (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ (ρ : ℕ → ℕ) (τ b : ℝ) (c : ℕ → ℝ), StrictMono ρ →
    Tendsto (q ∘ ρ) atTop atTop → Profile N x q ρ τ b c →
    ∃ lo hi, PassageBounds q s F ρ lo hi ∧ PathFacts s t p₁ τ (b - jumpCubic c) c lo hi

/-- Vertex set reached from the marks in the undirected graph. -/
def reached {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Fin n)) :=
  univ.filter fun i => ∃ j ∈ M, G.Reachable j i

def avoidsEdges {n : ℕ} (G : SimpleGraph (Fin n)) (H : Finset (Fin n × Fin n)) :=
  ∀ e ∈ H, ¬G.Adj e.1 e.2

/-- Independent edge law specified by its joint absence probabilities.
Pairs in H have one orientation per tested edge and exclude loops. -/
def EdgeLaw {n : ℕ} (x : Fin n → ℝ) (q : ℝ) (ν : SimpleGraph (Fin n) → ℝ) :=
  (∀ G, 0 ≤ ν G) ∧
  ∀ H : Finset (Fin n × Fin n), (∀ e ∈ H, e.swap ∉ H) →
    (∑ G, if avoidsEdges G H then ν G else 0) =
      Real.exp (-(q * ∑ e ∈ H, x e.1 * x e.2))

/-- Independent marking after drawing the graph. -/
def markedLaw {n : ℕ} (x : Fin n → ℝ) (s : ℝ) (ν : SimpleGraph (Fin n) → ℝ)
    (P : SimpleGraph (Fin n) × Finset (Fin n) → Prop) :=
  ∑ z, if P z then ν z.1 * draw x s z.2 else 0

def graphCDF {n : ℕ} (x : Fin n → ℝ) (s : ℝ) (ν : SimpleGraph (Fin n) → ℝ) (u : ℝ) :=
  markedLaw x s ν (fun z => (∑ i ∈ reached z.1 z.2, x i) ≤ u)

/-- Independent exponential clocks, specified by joint survival probabilities. -/
def ClockLaw {n : ℕ} (x : Fin n → ℝ) (q : ℝ) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (a : Ω → Fin n → ℝ) :=
  (∀ i, Measurable (fun ω => a ω i)) ∧
  ∀ (D : Finset (Fin n)) (w : Fin n → ℝ), (∀ i ∈ D, 0 ≤ w i) →
    μ.real {ω | ∀ i ∈ D, w i < a ω i} = Real.exp (-(∑ i ∈ D, (q*x i)*w i))

/-- Clock moments on a probability space with the null service ties omitted. -/
def ClockEstimate {n : ℕ} (x : Fin n → ℝ) (q s K : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
    (a : Ω → Fin n → ℝ) (e : Ω → ℝ),
    ClockLaw x q μ a ∧ (∀ ω, avoidsEnds x q s (a ω)) ∧
    (∀ ω u, u ∈ Set.Icc (1/2 : ℝ) 2 →
      |exploration x q (a ω) u - drift (fun i => q*x i) q u| ≤ e ω) ∧
    Integrable (fun ω => e ω ^ 2) μ ∧
    (∫ ω, e ω ^ 2 ∂μ) ≤ K * size (fun i => q*x i)

abbrev MassSpace : Type := ↥(lp (fun _ : ℕ => ℝ) 2)

def componentRow {n : ℕ} (x : Fin n → ℝ) (G : SimpleGraph (Fin n))
    (i : Fin (Fintype.card G.ConnectedComponent)) :=
  ∑ j with (Fintype.equivFin G.ConnectedComponent) (G.connectedComponentMk j) = i, x j

/-- The decreasing component masses, padded by zeros in ℓ². -/
def masses {n : ℕ} (x : Fin n → ℝ) (G : SimpleGraph (Fin n)) : MassSpace :=
  ∑ i : Fin (Fintype.card G.ConnectedComponent),
    lp.single (E := fun _ : ℕ => ℝ) 2 i.val (ranked (componentRow x G) i.val)

/-- Marking expectation over a finite subset of the coordinates. -/
def finiteMark (s : ℝ) (f : ℝ → ℝ) (z : ℕ → ℝ) (S : Finset ℕ) :=
  ∑ A ∈ S.powerset, (∏ i ∈ A, (1-Real.exp (-(s*z i)))) *
    (∏ i ∈ S \ A, Real.exp (-(s*z i))) * f (∑ i ∈ A, z i)

/-- Marking kernel evaluated on a real test. Absolute values extend the
kernel from nonnegative masses to the entire real sequence space. -/
def markKernel (s : ℝ) (f : ℝ → ℝ) (z : MassSpace) :=
  limUnder atTop fun m => finiteMark s f (fun i => |z i|) (range m)

structure GraphArray where
  N : ℕ → ℕ
  x : ∀ n, Fin (N n) → ℝ
  q : ℕ → ℝ
  ν : ∀ n, SimpleGraph (Fin (N n)) → ℝ
  row : ∀ n, 0 < N n
  pos : ∀ n i, 0 < x n i
  rate : ∀ n, 0 < q n
  edges : ∀ n, EdgeLaw (x n) (q n) (ν n)

def GraphArray.observation (A : GraphArray) (s : ℝ) (n : ℕ) :=
  graphCDF (A.x n) s (A.ν n)

/-- Weak convergence of the decreasing component mass law on ℓ²,
tested on bounded continuous functions. -/
def MassLimit (A : GraphArray) (μ : @Measure MassSpace (borel MassSpace)) :=
  letI : MeasurableSpace MassSpace := borel MassSpace
  ∀ f : MassSpace → ℝ, Continuous f → (∃ C : ℝ, ∀ z, |f z| ≤ C) →
    Tendsto (fun n => ∑ G, A.ν n G * f (masses (A.x n) G)) atTop (𝓝 (∫ z, f z ∂μ))

/-- Weak convergence of scalar laws. -/
def WeakReal (M : ℕ → Measure ℝ) (L : Measure ℝ) :=
  ∀ f : ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    Tendsto (fun n => ∫ x, f x ∂M n) atTop (𝓝 (∫ x, f x ∂L))

/-- The supremum of the negative exploration driven by exponential clocks. -/
def GraphArray.supremumLaw (A : GraphArray) (n : ℕ) (u : ℝ) :=
  (Measure.pi (fun i => ProbabilityTheory.expMeasure (A.q n * A.x n i))).map
    (fun a => crossing (A.x n) (A.q n) a u)

/-- Suprema along a homogeneous reference array converge at a continuity level. -/
def ReferenceSuprema (A : GraphArray) (s : ℝ) (p : ℝ → ℝ) :=
  Tendsto A.q atTop atTop ∧ ∀ u : ℝ, 0 < u → ∃ L : Measure ℝ,
    IsProbabilityMeasure L ∧ WeakReal (fun n => A.supremumLaw n u) L ∧
      L.real (Set.Ioi s) = p u ∧ L.real (Set.Ici s) = p u

section Paths

variable {Ω : Type}

def peak (H : Ω → ℝ → ℝ) (u : ℝ) (ω : Ω) := sSup (H ω '' Set.Icc 0 u)

def height (B J : Ω → ℝ → ℝ) (τ κ : ℝ) (ω : Ω) (w : ℝ) :=
  -(Real.sqrt κ * B ω w + τ*w - κ*w^2/2 + J ω w)

def basePath (B : Ω → ℝ → ℝ) (a : ℝ) (ω : Ω) (w : ℝ) :=
  -(B ω w + a*w - w^2/2)

def jumpPrefix (c : ℕ → ℝ) (T : Ω → ℕ → ℝ) (m : ℕ) (ω : Ω) (w : ℝ) :=
  ∑ i ∈ range m, c i * ((if T ω i ≤ w then 1 else 0) - c i*w)

def noPrefix (c : ℕ → ℝ) (T : Ω → ℕ → ℝ) (m : ℕ) (u : ℝ) :=
  {ω | ∀ i ∈ range m, c i = 0 ∨ u < T ω i}

def tube (B : Ω → ℝ → ℝ) (t r ε : ℝ) :=
  {ω | ∀ w ∈ Set.Icc (0:ℝ) 1, |basePath B t ω w - r*w| < ε}

/-- Path estimates for the Brownian motion B, exponential times T and
compensated jump sum J on a common probability space. -/
structure ProcessFacts [MeasurableSpace Ω] (μ : Measure Ω) (B J : Ω → ℝ → ℝ)
    (T : Ω → ℕ → ℝ) (s t p₁ τ κ : ℝ) (c : ℕ → ℝ) : Prop where
  bounds : ∀ u : ℝ, 0 < u → ∀ ω, BddAbove (height B J τ κ ω '' Set.Icc 0 u) ∧
    ∀ a, BddAbove (basePath B a ω '' Set.Icc 0 u)
  measurable : ∀ u : ℝ, 0 < u → Measurable (peak (height B J τ κ) u) ∧
    ∀ m, Measurable (peak (height B (jumpPrefix c T m) τ κ) u)
  approximation : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ω u, 0 ≤ u →
    Tendsto (fun m => jumpPrefix c T (φ m) ω u) atTop (𝓝 (J ω u))
  prefixes : ∀ u : ℝ, 0 < u → WeakReal
    (fun m => μ.map (peak (height B (jumpPrefix c T m) τ κ) u)) (μ.map (peak (height B J τ κ) u))
  maximal : ∀ u : ℝ, 0 < u → ∀ m, ∀ θ : ℝ, 0 < θ → ∀ δ : ℝ, 0 < δ →
    μ.real {ω | s-δ < peak (height B (jumpPrefix c T m) τ κ) u ω} ≤ prefixTest s τ κ c u θ δ m
  residual : ∀ m, ∀ u : ℝ, 0 < u →
    let Z := fun ω => J ω u - jumpPrefix c T m ω u
    Integrable Z μ ∧ Integrable (fun ω => Z ω ^ 2) μ ∧
    -(u^2 * jumpCubic c / 2) ≤ (∫ ω, Z ω ∂μ) ∧ (∫ ω, Z ω ∂μ) ≤ 0 ∧
    (∫ ω, Z ω ^ 2 ∂μ) - (∫ ω, Z ω ∂μ)^2 ≤ u * jumpCubic c
  avoidance : ∀ m, ∀ u : ℝ, 0 < u →
    μ.real (noPrefix c T m u) = Real.exp (-(u * ∑ i ∈ range m, c i))
  gaussian : 0 < κ → ∀ m, ∀ u : ℝ, 0 < u → ∀ h : ℝ,
    let Z := fun ω => J ω u - jumpPrefix c T m ω u
    μ.real (noPrefix c T m u ∩ {ω | Real.sqrt κ * B ω u + Z ω < -h}) =
      μ.real (noPrefix c T m u) * ∫ ω, normalTail ((h + Z ω)/Real.sqrt (κ*u)) ∂μ
  reflection : ∀ a : ℝ, ReflectionBounds s a 0 (fun u => μ.real {ω | s ≤ peak (basePath B a) u ω}) ∧
    ∀ ε : ℝ, 0 < ε → ReflectionBounds s a ε (fun u => μ.real {ω | s+ε*u < peak (basePath B a) u ω})
  independent : ∀ a C ε u : ℝ, 0 < u →
    let E := {ω | J ω u + C*u ≤ ε*u}
    let H := {ω | s + ε*u < peak (basePath B a) u ω}
    μ.real (E ∩ H) = μ.real E * μ.real H
  reference : μ.real {ω | s ≤ peak (basePath B t) 1 ω} = p₁
  support : 0 < c 0 → ∀ r ε : ℝ, 0 < ε → 0 < μ.real (tube B t r ε) ∧
    μ.real ({ω | T ω 0 ≤ 1/2} ∩ tube B t r ε) =
      (1-Real.exp (-(c 0/2))) * μ.real (tube B t r ε)

end Paths

/-- Convergence of the finite running suprema along each convergent profile. -/
def ProfileLimits (A : GraphArray) (s t p₁ : ℝ) :=
  ∀ (ρ : ℕ → ℕ) (τ b : ℝ) (c : ℕ → ℝ), StrictMono ρ →
    Tendsto (A.q ∘ ρ) atTop atTop → Profile A.N A.x A.q ρ τ b c →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (B J : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ),
      ProcessFacts μ B J T s t p₁ τ (b-jumpCubic c) c ∧ ∀ u : ℝ, 0 < u →
        WeakReal (fun k => A.supremumLaw (ρ k) u)
          (μ.map (peak (height B J τ (b-jumpCubic c)) u))

/-- A standard Brownian motion and independent exponential clocks.
Zero weights do not impose a clock law. -/
structure DriverLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (B : Ω → ℝ → ℝ)
    (T : Ω → ℕ → ℝ) (c : ℕ → ℝ) : Prop where
  measurableB : Measurable B
  continuousB : ∀ ω, Continuous (B ω)
  brownian : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ
  measurableT : Measurable T
  survival : ∀ i, 0 < c i → ∀ u : ℝ, 0 ≤ u → μ.real {ω | u < T ω i} = Real.exp (-(u*c i))
  clocks : ProbabilityTheory.iIndepFun (fun i ω => T ω i) μ
  independent : ProbabilityTheory.IndepFun B T μ

/-- Reflection, support and the crossing probability of the reference path. -/
structure WienerCrossings {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : Ω → ℝ → ℝ) (s t p₁ : ℝ) : Prop where
  reflection : ∀ a : ℝ, ReflectionBounds s a 0 (fun u => μ.real {ω | s ≤ peak (basePath B a) u ω}) ∧
    ∀ ε : ℝ, 0 < ε → ReflectionBounds s a ε (fun u => μ.real {ω | s+ε*u < peak (basePath B a) u ω})
  reference : μ.real {ω | s ≤ peak (basePath B t) 1 ω} = p₁
  support : ∀ r ε : ℝ, 0 < ε → 0 < μ.real (tube B t r ε)

/-- Deterministic indices for constructing the jump sum on compact time intervals. -/
def jumpCut (c : ℕ → ℝ) (k : ℕ) := k + sInf {m : ℕ |
  jumpCubic c - ∑ i ∈ range m, c i ^ 3 ≤ ((1/2:ℝ)^k)^8 / ((k:ℝ)+1)^4}

def jumpSum {Ω : Type} (c : ℕ → ℝ) (T : Ω → ℕ → ℝ) (ω : Ω) (w : ℝ) :=
  liminf (fun k => jumpPrefix c T (jumpCut c k) ω w) atTop

/-- Weak convergence of the scalar running supremum to the law driven by
Brownian motion and exponential clocks for each convergent profile. -/
def DriverLimits (A : GraphArray) (s t p₁ : ℝ) :=
  ∀ (ρ : ℕ → ℕ) (τ b : ℝ) (c : ℕ → ℝ), StrictMono ρ →
    Tendsto (A.q ∘ ρ) atTop atTop → Profile A.N A.x A.q ρ τ b c →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (B : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ), DriverLaw μ B T c ∧ WienerCrossings μ B s t p₁ ∧
      ∀ u : ℝ, 0 < u → WeakReal (fun k => A.supremumLaw (ρ k) u)
        (μ.map (peak (height B (jumpSum c T) τ (b-jumpCubic c)) u))

/-- The deterministic conditions in Aldous, Proposition 4, equations (8) to (10). -/
def Scaling (A : GraphArray) (t : ℝ) : Prop :=
  Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
  Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
  Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0)

namespace Forward

def running (f : ℝ → ℝ) (u : ℝ) := sSup (f '' Set.Icc 0 u)

def passage (f : ℝ → ℝ) (s : ℝ) := sInf {u : ℝ | 0 ≤ u ∧ s ≤ running f u}

def Excursion (f : ℝ → ℝ) (a b : ℝ) :=
  0 ≤ a ∧ a < b ∧ f a = running f a ∧ f b = f a ∧
    ∀ u ∈ Set.Ioo a b, f u < f a

/-- The coordinates are the excursion lengths in decreasing order, with multiplicities. -/
def Excursions (f : ℝ → ℝ) (z : MassSpace) :=
  (∀ i, 0 ≤ z i) ∧ ∀ (i : ℕ) (r : ℝ), 0 < r →
    (r < z i ↔ ∃ a b : Fin (i+1) → ℝ, Function.Injective a ∧
      ∀ j, Excursion f (a j) (b j) ∧ r < b j - a j)

end Forward

end Entrance
-- END SHARED DEFINITIONS

open Entrance
open scoped Classical

namespace EntranceChallenge

theorem queueIdentity (I : Type) [Fintype I] (y a : I → ℝ) (s q : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hs : 0 ≤ s) (hq : 0 < q) :
    ∃ n ≤ Fintype.card I + 1,
      work y a (horizon y a s q n) - q * horizon y a s q n = -s ∧
      IsLeast {u : ℝ | 0 ≤ u ∧ work y a u - q * u ≤ -s} (horizon y a s q n) := by sorry

theorem curvature (I : Type) [Fintype I] (y : I → ℝ) (q : ℝ)
    (hy : ∀ i, 0 ≤ y i) :
    size y ≤ 4 * (2 * drift y q 1 - drift y q 2) := by sorry

theorem driftTest (I : Type) [Fintype I] (y : I → ℝ) (q u e K : ℝ)
    (hy : ∀ i, 0 ≤ y i) (he : 0 ≤ e) (hk : 0 ≤ K)
    (hu : 1/2 ≤ u) (hv : u ≤ 1)
    (hd : drift y q u ≤ e) (ht : -K-e ≤ drift y q 2) :
    |drift y q 1| + size y ≤ 5*K + 22*e := by sorry

theorem scaleBound (I : Type) [Fintype I] (y : I → ℝ) (q M : ℝ)
    (hy : ∀ i, 0 ≤ y i) (hs : size y ≤ M) :
    (∑ i, (y i)^3) ≤ (1+M)^2*M ∧
    0 ≤ (∑ i, (y i)^2) - q - drift y q 1 ∧
    (∑ i, (y i)^2) - q - drift y q 1 ≤ ∑ i, (y i)^3 := by sorry

theorem squareBudget (c : ℕ → ℝ) (τ t K : ℝ)
    (h : ∀ n (v : ℝ), 1 ≤ v →
      v * (squareSum c n - (τ-t)) ≤ K + ∑ i ∈ range n, c i) :
    ∃ C, IsLUB (Set.range (squareSum c)) C ∧ C ≤ τ-t := by sorry

theorem identify (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (B R : Ω → ℝ → ℝ) (M N T : Ω → ℝ) (c : ℕ → ℝ) (τ t C : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hm : Antitone c)
    (hcS : IsLUB (Set.range (squareSum c)) C) (hC : C ≤ τ-t)
    (hb : ∀ ω u, u ∈ Set.Icc (0 : ℝ) 1 → B ω u ≤ M ω)
    (hr : ∀ ω u, u ∈ Set.Icc (0 : ℝ) 1 →
      (τ-t-C)*u + (if T ω ≤ u then c 0 else 0) ≤ R ω u)
    (hn : ∀ ω, IsLUB ((fun u => B ω u - R ω u) '' Set.Icc 0 1) (N ω))
    (hp : μ (late B M T) ≠ 0)
    (hi : MeasureTheory.Integrable M μ) (hj : MeasureTheory.Integrable N μ)
    (he : MeasureTheory.integral μ N = MeasureTheory.integral μ M) :
    τ = t ∧ ∀ i, c i = 0 := by sorry

theorem inputLimits (q s z m : ℕ → ℝ) (t : ℝ)
    (hq : ∀ n, 0 < q n) (hs : ∀ n, 0 < s n)
    (hu : Filter.Tendsto q Filter.atTop Filter.atTop)
    (hd : Filter.Tendsto (fun n => (q n)^2 * s n - q n) Filter.atTop (nhds t))
    (hc : Filter.Tendsto (fun n => (q n)^3 * z n) Filter.atTop (nhds 1))
    (hm : Filter.Tendsto (fun n => q n * m n) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => z n / (s n)^3) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun n => q n - 1 / s n) Filter.atTop (nhds t) ∧
    Filter.Tendsto (fun n => m n / s n) Filter.atTop (nhds 0) := by sorry

open Filter Topology MeasureTheory

theorem queueBounds (I : Type) [Fintype I] (x : I → ℝ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a : Ω → I → ℝ) (Y : Ω → ℝ) (s q : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : 0 < s) (hq : 0 < q) (hm : Measurable Y)
    (here : ∀ ω, IsLeast {w : ℝ | 0 ≤ w ∧
      work (fun i => q*x i) (a ω) w - q*w ≤ -s} (s/q + Y ω))
    (hclock : ∀ w : ℝ, 0 ≤ w → ∀ S, μ.real {ω | marked (a ω) w = S} = draw x (q*w) S)
    (u : ℝ) (hu : 0 < u) :
    μ.real {ω | Y ω ≤ u} ≤ massEvent x s (fun z => z ≤ u) ∧
    1 - μ.real {ω | Y ω ≤ u} ≤ massEvent x (s+q*u) (fun z => u < z) := by sorry

theorem trialIdentity (I : Type) [Fintype I] (x : I → ℝ) (r θ : ℝ) :
    (∑ S : Finset I, draw x r S * Real.exp (θ * ∑ i ∈ S, x i)) = trial x r θ := by sorry

theorem truncationBound (I : Type) [Fintype I] (x : I → ℝ) (s M C v : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hm : 0 ≤ M) (hM : ∀ i, x i ≤ M) (hs : 0 < s) (hv : 1 ≤ v)
    (h : Real.exp (-(C*v)) ≤ massEvent x s (fun z => z ≤ 1/v)) :
    s * truncation x v ≤ 2 * (1+s*M) * ((C+1)*v) := by sorry

theorem splitMoment (I : Type) [Fintype I] (x : I → ℝ) (r θ v : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hr : 0 ≤ r) (hθ : 0 ≤ θ) (hv : 0 < v) :
    trial x r θ ≤ Real.exp ((θ + r*θ*Real.exp (θ/v^2)/v^2) * truncation x v) := by sorry

theorem escapeTime (I : ℕ → Type) [∀ n, Fintype (I n)] (x : ∀ n, I n → ℝ)
    (s : ℝ) (q : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (C K : ℝ)
    (hx : ∀ n i, 0 ≤ x n i) (hs : 0 < s) (hq : ∀ n, 0 < q n)
    (hC : 0 < C) (hK : 0 < K)
    (hF : ∀ n u, 0 < u → F n u ≤ massEvent (x n) s (fun z => z ≤ u) ∧
      1 - F n u ≤ massEvent (x n) (s + q n*u) (fun z => u < z))
    (hlim : ∀ u, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (f u)))
    (hsmall : ∀ v : ℝ, 1 ≤ v → Real.exp (-(C*v)) ≤ f (1/v))
    (hlarge : ∀ᶠ u : ℝ in atTop, Real.exp (-(K*u^3)) ≤ 1 - f u) :
    Tendsto q atTop atTop := by sorry

theorem levelScale (I : Type) [Fintype I] (y : I → ℝ) (q s p C L : ℝ)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A D : Ω → ℝ → ℝ) (e : Ω → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hs : 0 < s) (hp : 0 < p) (hL : 0 < L) (hS : 0 < size y)
    (hD : ∀ ω u, 0 < u → IsLUB ((fun w => -A ω w) '' Set.Icc 0 u) (D ω u))
    (herr : ∀ ω u, u ∈ Set.Icc (1/2 : ℝ) 2 → |A ω u - drift y q u| ≤ e ω)
    (hi : Integrable (fun ω => e ω ^ 2) μ)
    (he : (∫ ω, e ω ^ 2 ∂μ) ≤ C * size y ∧ C < L^2*p)
    (h2 : p ≤ μ.real {ω | D ω 2 < s})
    (h1 : p ≤ μ.real {ω | s ≤ D ω 1 ∧ D ω (1/2) < s}) :
    |drift y q 1| + size y ≤ 10*s + (22*L)^2 := by sorry

theorem jumpTransform (I : Type) [Fintype I] (c : I → ℝ) (u θ : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hu : 0 ≤ u) (hθ : 0 ≤ θ) :
    Real.exp (θ*u * ∑ i, (c i)^2) * trial c u (-θ) ≤
      Real.exp (u * (∑ i, penalty (c i) θ) + u^2*θ/2 * ∑ i, (c i)^3) := by sorry

theorem subquadratic (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) (h3 : Summable (fun i => c i ^ 3)) :
    Tendsto (fun θ : ℝ => jumpRate c θ / θ^2) atTop (𝓝 0) := by sorry

theorem varianceRate (s τ κ K L : ℝ) (p : ℝ → ℝ) (c : ℕ → ℝ)
    (hs : 0 < s) (hk : 0 ≤ κ) (hL : 0 < L) (hc : ∀ i, 0 ≤ c i)
    (h3 : Summable (fun i => c i ^ 3)) (hn : normalizes p (s^2) L)
    (hu : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ θ : ℝ, 0 < θ →
      p u ≤ Real.exp (-θ * (s - |τ| * u - κ*u^2/2) +
        κ*θ^2*u/2 + u*jumpRate c θ + u^2*θ*K/2))
    (hl : 0 < κ → ∀ ε : ℝ, 0 < ε → ∃ (g : ℝ → ℝ) (l : ℝ), 0 < l ∧
      normalizes g ((s+ε)^2/κ) l ∧ ∀ᶠ u in 𝓝[>] 0, g u ≤ p u) :
    κ = 1 := by sorry

theorem clippedJensen (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (G : ℝ → ℝ) (s h K u : ℝ) (hs : 0 < s) (hh : s/2 ≤ h)
    (hZ : Integrable Z μ) (hZ2 : Integrable (fun ω => Z ω ^ 2) μ)
    (he : (∫ ω, Z ω ∂μ) ≤ 0) (h2 : (∫ ω, Z ω ^ 2 ∂μ) ≤ K*u)
    (ha : Antitone G) (hc : Continuous G) (hv : ConvexOn ℝ (Set.Ici 0) G)
    (hb : ∀ z, G z ∈ Set.Icc (0:ℝ) 1) :
    G (h + 2*K/s*u) ≤ ∫ ω, G (h + Z ω) ∂μ := by sorry

theorem shortBudget (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → ℝ → Ω → ℝ) (G : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (c : ℕ → ℝ)
    (s t τ K d : ℝ) (hs : 0 < s) (hd : 0 < d)
    (hn : normalizes p (s^2) (2*d*Real.exp (-(s*t))))
    (hg : ∀ u : ℝ, 0 < u → Antitone (G u) ∧ Continuous (G u) ∧
      ConvexOn ℝ (Set.Ici 0) (G u) ∧ ∀ z, G u z ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ v, normalizes (fun u => G u (s+v*u-u^2/2)) (s^2) (d*Real.exp (-(s*v))))
    (hZ : ∀ m, ∀ᶠ u : ℝ in 𝓝[>] 0,
      Integrable (Z m u) μ ∧ Integrable (fun ω => Z m u ω ^ 2) μ ∧
      (∫ ω, Z m u ω ∂μ) ≤ 0 ∧ (∫ ω, Z m u ω ^ 2 ∂μ) ≤ K*u ∧
      Real.exp (-(u * ∑ i ∈ range m, c i)) *
        (∫ ω, G u (s + (τ-squareSum c m)*u - u^2/2 + Z m u ω) ∂μ) ≤ p u) :
    ∃ C, IsLUB (Set.range (squareSum c)) C ∧ C ≤ τ + 2*K/s - t + Real.log 2 / s := by sorry

theorem driftAtLevel (c : ℕ → ℝ) (s t τ C d : ℝ) (p R : ℝ → ℝ)
    (H W : ℝ → ℝ → ℝ) (hs : 0 < s) (hd : 0 < d)
    (hC : IsLUB (Set.range (squareSum c)) C)
    (hn : normalizes p (s^2) (2*d*Real.exp (-(s*t))))
    (hr : normalizes R (s^2) (2*d*Real.exp (-(s*(τ-C)))))
    (hh : ∀ ε : ℝ, 0 < ε → normalizes (H ε) (s^2) (2*d*Real.exp (-(s*(τ-C+ε)))))
    (hw : ∀ ε : ℝ, 0 < ε → ∀ m, ∀ᶠ u : ℝ in 𝓝[>] 0,
      Real.exp (-(u * ∑ i ∈ range m, c i)) - (C-squareSum c m)/ε ≤ W ε u ∧ W ε u ≤ 1)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℝ in 𝓝[>] 0, W ε u * H ε u ≤ p u)
    (hhi : ∀ᶠ u : ℝ in 𝓝[>] 0, p u ≤ R u) :
    τ - C = t := by sorry

theorem identifyAtLevel (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B R : Ω → ℝ → ℝ) (M N T : Ω → ℝ) (c : ℕ → ℝ) (τ t C s : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hm : Antitone c)
    (hcS : IsLUB (Set.range (squareSum c)) C) (ha : τ - C = t)
    (hb : ∀ ω u, u ∈ Set.Icc (0:ℝ) 1 → B ω u ≤ M ω)
    (hr : ∀ ω u, u ∈ Set.Icc (0:ℝ) 1 → (if T ω ≤ u then c 0 else 0) ≤ R ω u)
    (hn : ∀ ω, IsLUB ((fun u => B ω u - R ω u) '' Set.Icc 0 1) (N ω))
    (hp : 0 < c 0 → 0 < μ.real (lateCrossing B M T s (c 0))) (hN : Measurable N)
    (hhit : μ.real {ω | s ≤ M ω} ≤ μ.real {ω | s ≤ N ω}) :
    τ = t ∧ ∀ i, c i = 0 := by sorry

theorem normalTailShape (u : ℝ) (hu : 0 < u) :
    Antitone (fun z => normalTail (z / Real.sqrt u)) ∧
    Continuous (fun z => normalTail (z / Real.sqrt u)) ∧
    ConvexOn ℝ (Set.Ici 0) (fun z => normalTail (z / Real.sqrt u)) ∧
    ∀ z, normalTail (z / Real.sqrt u) ∈ Set.Icc (0:ℝ) 1 := by sorry

theorem millsLimit :
    Tendsto (fun x => x * normalTail x * Real.exp (x^2/2)) atTop
      (𝓝 (Real.sqrt (2 * Real.pi))⁻¹) := by sorry

theorem normalShift (s v b : ℝ) (hs : 0 < s) :
    normalizes (fun u => normalTail ((s+v*u+b*u^2)/Real.sqrt u)) (s^2)
      ((Real.sqrt (2 * Real.pi))⁻¹ / s * Real.exp (-(s*v))) := by sorry

theorem reflectionLimit (s a δ : ℝ) (F : ℝ → ℝ) (hs : 0 < s)
    (hF : ∀ᶠ u : ℝ in 𝓝[>] 0,
      reflected a (s+δ*u) u ≤ F u ∧ F u ≤ reflected a (s+δ*u-u^2/2) u) :
    normalizes F (s^2) (2*((Real.sqrt (2 * Real.pi))⁻¹ / s) * Real.exp (-(s*(a+δ)))) := by sorry

theorem gaussianLower (s ε τ κ : ℝ) (η p : ℝ → ℝ) (hs : 0 < s)
    (hε : 0 < ε) (hk : 0 < κ) (hη : Tendsto η (𝓝[>] 0) (𝓝 1))
    (h : ∀ᶠ u : ℝ in 𝓝[>] 0, η u *
      normalTail ((s+ε+τ*u-κ*u^2/2) / Real.sqrt (κ*u)) ≤ p u) :
    ∃ (g : ℝ → ℝ) (l : ℝ), 0 < l ∧ normalizes g ((s+ε)^2/κ) l ∧
      ∀ᶠ u in 𝓝[>] 0, g u ≤ p u := by sorry

theorem terminalTest (s t : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 1 ≤ v →
      Real.exp (-(C*v)) ≤ normalTail ((s+t*(1/v)-(1/v)^2/2) / Real.sqrt (1/v)) := by sorry

theorem survivalTestBound (s t : ℝ) (hs : 0 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u →
      Real.exp (-(K*u^3)) ≤ survivalTest s t u := by sorry

theorem escapeFromObservation (I : ℕ → Type) [∀ n, Fintype (I n)] (x : ∀ n, I n → ℝ)
    (s t : ℝ) (q : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hx : ∀ n i, 0 ≤ x n i) (hs : 0 < s) (hq : ∀ n, 0 < q n)
    (hF : ∀ n u, 0 < u → F n u ≤ massEvent (x n) s (fun z => z ≤ u) ∧
      1 - F n u ≤ massEvent (x n) (s + q n*u) (fun z => u < z))
    (hlim : ∀ u, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (f u)))
    (hterminal : ∀ u ∈ Set.Ioc (0:ℝ) 1,
      normalTail ((s+t*u-u^2/2) / Real.sqrt u) ≤ f u)
    (hstrip : ∀ᶠ u : ℝ in atTop, survivalTest s t u ≤ 1 - f u) :
    Tendsto q atTop atTop := by sorry

theorem queueCrossing (n : ℕ) (x : Fin n → ℝ) (q s : ℝ) (a : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : 0 < q) (hs : 0 < s) (htie : avoidsEnds x q s a) :
    IsLeast {w : ℝ | 0 ≤ w ∧ exploration x q a w ≤ -s} (stopTime x q s a) ∧
      ∀ u : ℝ, 0 < u → (s ≤ crossing x q a u ↔ stopTime x q s a ≤ u) := by sorry

theorem shiftedCDF (s : ℝ) (q : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (p : ℝ → ℝ)
    (hs : 0 < s) (hq : ∀ n, 0 < q n) (hdiv : Tendsto q atTop atTop)
    (hmono : ∀ n, Monotone (F n)) (hc : ∀ u : ℝ, 0 < u → ContinuousAt p u)
    (hobs : ∀ u : ℝ, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (p u))) :
    ∀ u : ℝ, 0 < u → Tendsto (fun n => F n (u - s / q n)) atTop (𝓝 (p u)) := by sorry

theorem compactBounds (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → ℝ) (q : ℕ → ℝ)
    (s t K : ℝ) (F : ℕ → ℝ → ℝ) (p : ℝ → ℝ)
    (hN : ∀ n, 0 < N n) (hx : ∀ n i, 0 < x n i) (hq : ∀ n, 0 < q n) (hs : 0 < s)
    (hclock : ∀ n, ClockFacts (x n) (q n) s K (F n)) (hp : BrownianFacts s t p)
    (hobs : ∀ u : ℝ, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (p u))) :
    Tendsto q atTop atTop ∧
      (∀ u : ℝ, 0 < u → Tendsto (fun n => F n (u - s / q n)) atTop (𝓝 (p u))) ∧
      ScaleBounded N x q := by sorry

theorem extractWeights (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → ℝ) (q : ℕ → ℝ)
    (hx : ∀ n i, 0 < x n i) (hq : ∀ n, 0 < q n) (hb : ScaleBounded N x q)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (τ b : ℝ) (c : ℕ → ℝ), StrictMono ψ ∧ Profile N x q (φ ∘ ψ) τ b c := by sorry

theorem prefixUpper (s τ κ : ℝ) (c : ℕ → ℝ) (hi : ℝ → ℝ)
    (hc : ∀ i, 0 ≤ c i) (h3 : Summable (fun i => c i ^ 3))
    (h : PrefixFacts s τ κ c hi) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ θ : ℝ, 0 < θ →
      hi u ≤ Real.exp (-θ * (s - |τ| * u - κ*u^2/2) +
        κ*θ^2*u/2 + u*jumpRate c θ + u^2*θ*jumpCubic c/2) := by sorry

theorem identifyProfile (s t τ b : ℝ) (p : ℝ → ℝ) (c : ℕ → ℝ) (lo hi : ℝ → ℝ)
    (hs : 0 < s) (hp : BrownianFacts s t p)
    (hc : ∀ i, 0 ≤ c i) (ha : Antitone c) (h3 : Summable (fun i => c i ^ 3))
    (hb : jumpCubic c ≤ b) (h : PathFacts s t (p 1) τ (b-jumpCubic c) c lo hi)
    (hsand : ∀ u : ℝ, 0 < u → lo u ≤ p u ∧ p u ≤ hi u) :
    τ = t ∧ b = 1 ∧ ∀ i, c i = 0 := by sorry

theorem arrayConverse (N : ℕ → ℕ) (x : ∀ n, Fin (N n) → ℝ) (q : ℕ → ℝ)
    (s t K : ℝ) (F : ℕ → ℝ → ℝ) (p : ℝ → ℝ)
    (hN : ∀ n, 0 < N n) (hx : ∀ n i, 0 < x n i) (hq : ∀ n, 0 < q n) (hs : 0 < s)
    (hclock : ∀ n, ClockFacts (x n) (q n) s K (F n)) (hp : BrownianFacts s t p)
    (hpath : LimitFacts N x q s t (p 1) F)
    (hobs : ∀ u : ℝ, 0 < u → Tendsto (fun n => F n u) atTop (𝓝 (p u))) :
    Tendsto q atTop atTop ∧
    Tendsto (fun n => moment 3 (x n) / (moment 2 (x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => q n - 1 / moment 2 (x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (x n) / moment 2 (x n)) atTop (𝓝 0) := by sorry

theorem markedSubsetLaw (n : ℕ) (x : Fin n → ℝ) (q s : ℝ)
    (ν : SimpleGraph (Fin n) → ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Ω → Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : 0 < q) (hs : 0 < s) (hν : EdgeLaw x q ν) (ha : ClockLaw x q μ a)
    (htie : ∀ ω, avoidsEnds x q s (a ω)) (S : Finset (Fin n)) :
    markedLaw x s ν (fun z => reached z.1 z.2 = S) =
      μ.real {ω | marked (a ω) (stopTime x q s (a ω)) = S} := by sorry

theorem graphQueue (n : ℕ) (x : Fin n → ℝ) (q s : ℝ)
    (ν : SimpleGraph (Fin n) → ℝ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Ω → Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : 0 < q) (hs : 0 < s) (hν : EdgeLaw x q ν) (ha : ClockLaw x q μ a)
    (htie : ∀ ω, avoidsEnds x q s (a ω)) :
    ∀ u, μ.real {ω | stopTime x q s (a ω) - s/q ≤ u} = graphCDF x s ν u := by sorry

theorem markContinuity (s L : ℝ) (f : ℝ → ℝ) (hs : 0 < s) (hL : 0 ≤ L)
    (hf : ∀ a b, |f a - f b| ≤ L * |a-b|) :
    (∀ z : MassSpace, Tendsto (fun m => finiteMark s f (fun i => |z i|) (range m))
      atTop (𝓝 (markKernel s f z))) ∧
    (∀ z w : MassSpace, |markKernel s f z - markKernel s f w| ≤
      s * L * ‖z-w‖ * (‖z‖ + ‖w‖)) ∧ Continuous (markKernel s f) := by sorry

theorem markComponents (n : ℕ) (x : Fin n → ℝ) (s : ℝ) (G : SimpleGraph (Fin n))
    (f : ℝ → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ M, draw x s M * f (∑ i ∈ reached G M, x i)) = markKernel s f (masses x G) := by sorry

theorem massTransfer (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s : ℝ) (p : ℝ → ℝ) (hs : 0 < s) (hA : MassLimit A μ) (hB : MassLimit B μ)
    (hp : ∀ u, 0 < u → ContinuousAt p u)
    (href : ∀ u, 0 < u → Tendsto (fun n => B.observation s n u) atTop (𝓝 (p u))) :
    ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u)) := by sorry

theorem graphConverse (A : GraphArray) (s t K : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hclock : ∀ n, ClockEstimate (A.x n) (A.q n) s K) (hp : BrownianFacts s t p)
    (hpath : LimitFacts A.N A.x A.q s t (p 1) (A.observation s))
    (hobs : ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by sorry

theorem massConverse (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s t K : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hclock : ∀ n, ClockEstimate (A.x n) (A.q n) s K) (hp : BrownianFacts s t p)
    (hpath : LimitFacts A.N A.x A.q s t (p 1) (A.observation s))
    (hA : MassLimit A μ) (hB : MassLimit B μ)
    (href : ∀ u, 0 < u → Tendsto (fun n => B.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by sorry

theorem signMaximum (n : ℕ) (w rank : Fin n → ℝ)
    (U : (Fin n → Bool) → Finset (Fin n))
    (hU : ∀ σ, ∀ i ∈ U σ, ∀ j, rank j ≤ rank i → j ∈ U σ) :
    (∑ σ : Fin n → Bool, (∑ i ∈ U σ, if σ i then w i else -w i)^2) ≤
      8 * (Fintype.card (Fin n → Bool) : ℝ) * ∑ i, (w i)^2 := by sorry

theorem clockEstimate (n : ℕ) (x : Fin n → ℝ) (q s : ℝ)
    (hx : ∀ i, 0 < x i) (hq : 0 < q) (hs : 0 < s) : ClockEstimate x q s 128 := by sorry

theorem graphNecessity (A : GraphArray) (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hp : BrownianFacts s t p) (hpath : LimitFacts A.N A.x A.q s t (p 1) (A.observation s))
    (hobs : ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by sorry

theorem massNecessity (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s) (hp : BrownianFacts s t p)
    (hpath : LimitFacts A.N A.x A.q s t (p 1) (A.observation s))
    (hA : MassLimit A μ) (hB : MassLimit B μ)
    (href : ∀ u, 0 < u → Tendsto (fun n => B.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by sorry

theorem weakCrossing (M : ℕ → Measure ℝ) (L : Measure ℝ) (s : ℝ)
    (hM : ∀ n, IsProbabilityMeasure (M n)) (hL : IsProbabilityMeasure L) (hw : WeakReal M L) :
    (∀ v < L.real (Set.Ioi s), ∀ᶠ n in atTop, v ≤ (M n).real (Set.Ioi s)) ∧
    (∀ v > L.real (Set.Ici s), ∀ᶠ n in atTop, (M n).real (Set.Ici s) ≤ v) := by sorry

theorem supremumCDF (A : GraphArray) (n : ℕ) (s u : ℝ) (hs : 0 < s) (hu : 0 < u) :
    IsProbabilityMeasure (A.supremumLaw n u) ∧
      (A.supremumLaw n u).real (Set.Ici s) = A.observation s n (u-s/A.q n) := by sorry

theorem referenceObservation (A : GraphArray) (s : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hc : ∀ u, 0 < u → ContinuousAt p u) (hr : ReferenceSuprema A s p) :
    ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u)) := by sorry

theorem processComparisons (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B J : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ) (s t p₁ τ κ : ℝ)
    (c : ℕ → ℝ) (hs : 0 < s) (hc : ∀ i, 0 ≤ c i)
    (h : ProcessFacts μ B J T s t p₁ τ κ c) :
    PathFacts s t p₁ τ κ c (fun u => μ.real {ω | s < peak (height B J τ κ) u ω})
      (fun u => μ.real {ω | s ≤ peak (height B J τ κ) u ω}) := by sorry

theorem profilePassage (A : GraphArray) (s t p₁ : ℝ) (hs : 0 < s)
    (h : ProfileLimits A s t p₁) :
    LimitFacts A.N A.x A.q s t p₁ (A.observation s) := by sorry

theorem singleMarkConverse (A : GraphArray) (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hp : BrownianFacts s t p) (h : ProfileLimits A s t (p 1))
    (hobs : ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by sorry

theorem componentConverse (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s) (hp : BrownianFacts s t p)
    (h : ProfileLimits A s t (p 1)) (hA : MassLimit A μ) (hB : MassLimit B μ)
    (hr : ReferenceSuprema B s p) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by sorry

theorem prefixMaximum (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ) (c : ℕ → ℝ)
    (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i) (s τ κ u : ℝ) (hk : 0 ≤ κ) (hu : 0 < u)
    (m : ℕ) (θ δ : ℝ) (hθ : 0 < θ) (hδ : 0 < δ) :
    μ.real {ω | s-δ < peak (height B (jumpPrefix c T m) τ κ) u ω} ≤
      prefixTest s τ κ c u θ δ m := by sorry

theorem driverPaths (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ) (c : ℕ → ℝ)
    (h : DriverLaw μ B T c) (hc : ∀ i, 0 ≤ c i) (hsum : Summable (fun i => c i ^ 3))
    (s t p₁ τ κ : ℝ) (hk : 0 ≤ κ) (hw : WienerCrossings μ B s t p₁) :
    ∃ T' : Ω → ℕ → ℝ, T' =ᵐ[μ] T ∧ ProcessFacts μ B (jumpSum c T') T' s t p₁ τ κ c := by sorry

theorem driverMarkConverse (A : GraphArray) (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s)
    (hp : BrownianFacts s t p) (h : DriverLimits A s t (p 1))
    (hobs : ∀ u, 0 < u → Tendsto (fun n => A.observation s n u) atTop (𝓝 (p u))) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by sorry

theorem driverComponentConverse (A B : GraphArray) (μ : @Measure MassSpace (borel MassSpace))
    (s t : ℝ) (p : ℝ → ℝ) (hs : 0 < s) (hp : BrownianFacts s t p)
    (h : DriverLimits A s t (p 1)) (hA : MassLimit A μ) (hB : MassLimit B μ)
    (hr : ReferenceSuprema B s p) :
    Tendsto A.q atTop atTop ∧
    Tendsto (fun n => moment 3 (A.x n) / (moment 2 (A.x n))^3) atTop (𝓝 1) ∧
    Tendsto (fun n => A.q n - 1 / moment 2 (A.x n)) atTop (𝓝 t) ∧
    Tendsto (fun n => largest (A.x n) / moment 2 (A.x n)) atTop (𝓝 0) := by sorry

theorem profileSupremum (A : GraphArray) (ρ : ℕ → ℕ) (τ b : ℝ) (c : ℕ → ℝ)
    (hp : Profile A.N A.x A.q ρ τ b c) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (T : Ω → ℕ → ℝ) (h : DriverLaw μ B T c)
    (u : ℝ) (hu : 0 < u) :
    WeakReal (fun k => A.supremumLaw (ρ k) u)
      (μ.map (peak (height B (jumpSum c T) τ (b-jumpCubic c)) u)) := by sorry

theorem universalProfiles (A : GraphArray) (s t p₁ : ℝ) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ)
    (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (hw : WienerCrossings μ B s t p₁) : DriverLimits A s t p₁ := by sorry

theorem scaledProfile (A : GraphArray) (t : ℝ) (ha : Scaling A t) :
    Tendsto A.q atTop atTop ∧ Profile A.N A.x A.q id t 1 (fun _ => 0) := by sorry

theorem uniformExample (t : ℝ) : ∃ A : GraphArray, Scaling A t ∧
    ∀ n, A.N n = (n+1)^3 ∧ ∀ i, A.x n i = 1 / ((n:ℝ)+1)^2 := by sorry

theorem wienerLaw (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → ℝ → ℝ) (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ) (s t : ℝ) (hs : 0 < s) :
    let p := fun u => μ.real {ω | s ≤ peak (basePath B t) u ω}
    BrownianFacts s t p ∧ WienerCrossings μ B s t (p 1) ∧
    ∀ u : ℝ, 0 < u → μ.real {ω | s < peak (basePath B t) u ω} = p u := by sorry

theorem markedCriterion (A : GraphArray) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (s t : ℝ) (hs : 0 < s) :
    (∀ u : ℝ, 0 < u → Tendsto (fun n => A.observation s n u) atTop
      (𝓝 (μ.real {ω | s ≤ peak (basePath B t) u ω}))) ↔ Scaling A t := by sorry

theorem commonLimit (A G : GraphArray) (t : ℝ) (ν : @Measure MassSpace (borel MassSpace))
    (hG : Scaling G t) (ha : MassLimit A ν) (hg : MassLimit G ν)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Ω → ℝ → ℝ) (hm : Measurable B) (hc : ∀ ω, Continuous (B ω))
    (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ) :
    Scaling A t := by sorry

theorem existsWiener :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (B : Ω → ℝ → ℝ), Measurable B ∧ (∀ ω, Continuous (B ω)) ∧
      ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ := by sorry

theorem entranceCriterion (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (t : ℝ) :
    letI := borel MassSpace
    ∃ Z : Ω → MassSpace, Measurable Z ∧
      (∀ᵐ ω ∂μ, Forward.Excursions (basePath B t ω) (Z ω)) ∧
      ∀ A : GraphArray, MassLimit A (μ.map Z) ↔ Scaling A t := by sorry

theorem rankedCriterion (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (t : ℝ)
    (Z : Ω → MassSpace) (hZ : @Measurable Ω MassSpace _ (borel MassSpace) Z)
    (he : ∀ᵐ ω ∂μ, Forward.Excursions (basePath B t ω) (Z ω)) (A : GraphArray) :
    letI := borel MassSpace
    MassLimit A (μ.map Z) ↔ Scaling A t := by sorry

theorem sharedCriterion (A G : GraphArray) (t : ℝ) (ν : @Measure MassSpace (borel MassSpace))
    (hG : Scaling G t) (hg : MassLimit G ν) :
    MassLimit A ν ↔ Scaling A t := by sorry

theorem markedExcursions (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (B : Ω → ℝ → ℝ) (hm : Measurable B)
    (hc : ∀ ω, Continuous (B ω)) (hb : ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ)
    (s t : ℝ) (hs : 0 < s)
    (Z : Ω → MassSpace) (hZ : @Measurable Ω MassSpace _ (borel MassSpace) Z)
    (he : ∀ᵐ ω ∂μ, Forward.Excursions (basePath B t ω) (Z ω))
    (L : ℝ) (f : ℝ → ℝ) (hL : 0 ≤ L) (hB : ∃ C : ℝ, ∀ u, |f u| ≤ C)
    (hf : ∀ u v, |f u - f v| ≤ L * |u-v|) :
    (∫ ω, markKernel s f (Z ω) ∂μ) = ∫ ω, f (Forward.passage (basePath B t ω) s) ∂μ := by sorry

end EntranceChallenge
