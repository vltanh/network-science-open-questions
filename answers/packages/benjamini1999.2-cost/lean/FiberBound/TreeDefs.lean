module

public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
open Finset
open scoped Classical
noncomputable section

open MeasureTheory

namespace FiberBound

/-- Free product of involutions whose left Cayley tree indexes the fibers. -/
abbrev Base (H : Type) := Monoid.CoprodI (fun _ : H => Multiplicative (ZMod 2))

/-- A tree vertex and the label of a point in its fiber. -/
abbrev Vertex (H : Type) := Base H × H

variable {H : Type}

/-- Crossing the tree edge with label `i`. -/
def step (i : H) : Base H :=
  Monoid.CoprodI.of (i := i) (M := fun _ : H => Multiplicative (ZMod 2))
    (Multiplicative.ofAdd (1 : ZMod 2))

/-- The edge of label i joins the complements of i at the adjacent fibers. -/
def linked (v w : Vertex H) : Prop :=
  ∃ i : H, w.1 = step i * v.1 ∧ v.2 ≠ i ∧ w.2 ≠ i

variable {V : Type}

/-- The number of neighbors of v in K. -/
def induced (R : V → V → Prop) (K : Finset V) (v : V) : ℝ :=
  ((K.filter (R v)).card : ℝ)

/-- Mean degrees of nonempty finite induced subgraphs. -/
def finiteScores (R : V → V → Prop) : Set ℝ :=
  {d | ∃ K : Finset V, K.Nonempty ∧ d = (∑ v ∈ K, induced R K v) / K.card}

/-- Extend a translation of a group to all its labeled fibers. -/
def shift {A : Type} [Group A] (x : A) : Equiv.Perm (A × H) :=
  (Equiv.mulRight x).prodCongr (Equiv.refl H)

/-- A partition into finite cells, indexed by the vertices they contain. -/
def cells (C : V → Finset V) : Prop :=
  (∀ v, v ∈ C v) ∧ ∀ v w, w ∈ C v → C w = C v

variable {G : Type} [Group G]

/-- The action of the Cayley group in the flag coordinates. -/
def move (e : G ≃ V) (g : G) : Equiv.Perm V :=
  (e.symm.trans (Equiv.mulLeft g)).trans e

/-- The given coordinates realize a Cayley graph for the symmetric generating set S. -/
def cayley (R : V → V → Prop) (e : G ≃ V) (S : Finset G) : Prop :=
  1 ∉ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
  (∀ g h : G, R (e g) (e h) ↔ g⁻¹ * h ∈ S)

/-- Root degree under partitions with measurable cells and a measure-preserving
realization of the left translations. The partition opens every internal bond. -/
def lawScores (R : V → V → Prop) (e : G ≃ V) : Set ℝ :=
  {d | ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω)
      (C : Ω → V → Finset V), IsProbabilityMeasure μ ∧
    (∀ ω, cells (C ω)) ∧
    (∀ v, ∀ B : Set (Finset V), MeasurableSet {ω | C ω v ∈ B}) ∧
    (∀ g : G, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
      ∀ ω v, C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    d = ∫ ω, induced R (C ω (e 1)) (e 1) ∂μ}

/-- Degrees and attainable values for the complement ports. -/
def inside (K : Finset (Vertex H)) (v : Vertex H) := induced linked K v

def finiteMeans (H : Type) := finiteScores (linked (H := H))

def invariantMeans (e : G ≃ Vertex H) := lawScores linked e

/-- A Cayley presentation whose left action contains the right translations of the tree. -/
def presentation (e : G ≃ Vertex H) (S : Finset G) : Prop :=
  1 ∉ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
  (∀ g h : G, linked (e g) (e h) ↔ g⁻¹ * h ∈ S) ∧
  ∀ x : Base H, ∃ g : G, move e g = shift x

/-- Root means obtainable from a uniform finite family of finite-cell
partitions preserved by the left translations, with repetitions allowed. -/
def periodicMeans (e : G ≃ Vertex H) : Set ℝ :=
  {d | ∃ (Ω : Type) (_f : Fintype Ω) (C : Ω → Vertex H → Finset (Vertex H)),
    Nonempty Ω ∧ (∀ ω, cells (C ω)) ∧
    (∀ g : G, ∃ τ : Equiv.Perm Ω, ∀ ω v,
      C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    d = (∑ ω, inside (C ω (e 1)) (e 1)) / Fintype.card Ω}

end FiberBound
