module

public import FiberBound.TreeDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiberBound

open MeasureTheory
variable {V G : Type} [Group G]

/-- Each open bond joins adjacent vertices. Its connected component is finite. -/
def finiteBonds (R B : V → V → Prop) : Prop :=
  (∀ v w, B v w → R v w ∧ B w v) ∧
    ∀ v, {w | Relation.ReflTransGen B v w}.Finite

/-- Root degrees in a space of invariant random open subgraphs with finite clusters.
One can restrict a canonical percolation law to its invariant conull set of such subgraphs. -/
def bondScores (R : V → V → Prop) (e : G ≃ V) (S : Finset G) : Set ℝ :=
  {b | ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (B : Ω → V → V → Prop),
    IsProbabilityMeasure μ ∧ (∀ ω, finiteBonds R (B ω)) ∧
    (∀ v w, MeasurableSet {ω | B ω v w}) ∧
    (∀ g : G, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
      ∀ ω v w, B (τ ω) (move e g v) (move e g w) ↔ B ω v w) ∧
    b = ∫ ω, (∑ s ∈ S, if B ω (e 1) (e s) then (1:ℝ) else 0) ∂μ}

/-- Edge boundary divided by volume for nonempty finite vertex sets. -/
def boundaryRatios (e : G ≃ V) (S : Finset G) : Set ℝ :=
  {c | ∃ K : Finset V, K.Nonempty ∧
    c = (∑ v ∈ K, ∑ s ∈ S, if e (e.symm v*s) ∉ K then (1:ℝ) else 0) / K.card}

/-- Invariant bond laws with a prescribed probability that the root lies
in an infinite open cluster. The score is the expected open degree. -/
def rootScores (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (θ : ℝ) : Set ℝ :=
  {z | ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (B : Ω → V → V → Prop),
    IsProbabilityMeasure μ ∧ (∀ ω v w, B ω v w → R v w ∧ B ω w v) ∧
    (∀ v w, MeasurableSet {ω | B ω v w}) ∧
    (∀ g : G, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
      ∀ ω v w, B (τ ω) (move e g v) (move e g w) ↔ B ω v w) ∧
    θ = μ.real {ω | {v | Relation.ReflTransGen (B ω) (e 1) v}.Infinite} ∧
    z = ∫ ω, (∑ s ∈ S, if B ω (e 1) (e s) then (1:ℝ) else 0) ∂μ}

/-- A nonamenable Cayley graph at exact degree d with finite-set and bond thresholds a and b. -/
def realized (d : ℕ) (a b : ℝ) : Prop :=
  ∃ (V G : Type) (_ : Countable V) (_ : Infinite V) (_ : Group G)
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G),
    cayley R e S ∧ S.card = d ∧ a < d ∧ IsGLB (boundaryRatios e S) (d-a) ∧
    IsLUB (finiteScores R) a ∧ IsLUB (bondScores R e S) b

end FiberBound
