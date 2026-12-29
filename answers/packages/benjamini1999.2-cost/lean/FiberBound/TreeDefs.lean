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

/-- The number of neighbors of v in K. -/
def inside (K : Finset (Vertex H)) (v : Vertex H) : ℝ :=
  ((K.filter (linked v)).card : ℝ)

/-- Mean degrees of the nonempty finite induced subgraphs. -/
def finiteMeans (H : Type) : Set ℝ :=
  {d | ∃ K : Finset (Vertex H), K.Nonempty ∧
    d = (∑ v ∈ K, inside K v) / K.card}

/-- Extend a tree translation to the labeled fibers. -/
def shift (x : Base H) : Equiv.Perm (Vertex H) :=
  (Equiv.mulRight x).prodCongr (Equiv.refl H)

/-- A partition into finite cells, indexed by the vertices they contain. -/
def cells (C : Vertex H → Finset (Vertex H)) : Prop :=
  (∀ v, v ∈ C v) ∧ ∀ v w, w ∈ C v → C w = C v

variable {G : Type} [Group G]

/-- The action of the Cayley group in the flag coordinates. -/
def move (e : G ≃ Vertex H) (g : G) : Equiv.Perm (Vertex H) :=
  (e.symm.trans (Equiv.mulLeft g)).trans e

/-- A Cayley presentation whose left action contains the right translations of the tree. -/
def presentation (e : G ≃ Vertex H) (S : Finset G) : Prop :=
  1 ∉ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
  (∀ g h : G, linked (e g) (e h) ↔ g⁻¹ * h ∈ S) ∧
  ∀ x : Base H, ∃ g : G, move e g = shift x

/-- Root degree under partitions with measurable cells and a measure-preserving
realization of the left translations. The partition opens every internal bond. -/
def invariantMeans (e : G ≃ Vertex H) : Set ℝ :=
  {d | ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω)
      (C : Ω → Vertex H → Finset (Vertex H)), IsProbabilityMeasure μ ∧
    (∀ ω, cells (C ω)) ∧
    (∀ v, ∀ B : Set (Finset (Vertex H)), MeasurableSet {ω | C ω v ∈ B}) ∧
    (∀ g : G, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
      ∀ ω v, C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    d = ∫ ω, inside (C ω (e 1)) (e 1) ∂μ}

/-- Root means obtainable from a uniform finite family of finite-cell
partitions preserved by the left translations, with repetitions allowed. -/
def periodicMeans (e : G ≃ Vertex H) : Set ℝ :=
  {d | ∃ (Ω : Type) (_f : Fintype Ω) (C : Ω → Vertex H → Finset (Vertex H)),
    Nonempty Ω ∧ (∀ ω, cells (C ω)) ∧
    (∀ g : G, ∃ τ : Equiv.Perm Ω, ∀ ω v,
      C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    d = (∑ ω, inside (C ω (e 1)) (e 1)) / Fintype.card Ω}

end FiberBound
