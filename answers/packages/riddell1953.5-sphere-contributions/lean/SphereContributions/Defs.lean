module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval

/-! Pinned hard-sphere diagrams, vertex cuts and finite grid sums.
The nonroot labels are the successors in `Fin (n+1)`. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

abbrev Vertex (n : ℕ) := Fin (n + 1)
abbrev Edge (n : ℕ) := Vertex n × Vertex n
abbrev Graph (n : ℕ) := Finset (Edge n)
abbrev Coordinate (n : ℕ) := Fin n × Fin 3
abbrev Positions (n : ℕ) := Coordinate n → ℝ
abbrev Lattice (n : ℕ) := Coordinate n → ℤ

variable {n : ℕ}

/-- Unit-diameter excluded volume. -/
def V : ℝ := 4 * Real.pi / 3

/-- Every potential bond occurs once with its smaller label first. -/
def bonds (n : ℕ) : Graph n := univ.filter (fun e => e.1 < e.2)

/-- Edges crossing the sides of a cut. -/
def crossing (S T : Finset (Vertex n)) : Graph n :=
  (bonds n).filter (fun e => e.1 ∈ S ∧ e.2 ∈ T ∨ e.2 ∈ S ∧ e.1 ∈ T)

/-- All cuts with at most one removed vertex. -/
def cuts (n : ℕ) : Finset (Graph n) :=
  univ.filter fun C => ∃ S T : Finset (Vertex n),
    S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧ n ≤ #(S ∪ T) ∧ C = crossing S T

/-- Every member of the cut family contains an edge of the graph. -/
def hits {E : Type} (D : Finset (Finset E)) (H : Finset E) : Prop :=
  ∀ C ∈ D, ¬ Disjoint C H

/-- Labelled stars with a prescribed edge count. -/
def stars (n m : ℕ) : Finset (Graph n) :=
  ((bonds n).powersetCard m).filter (hits (cuts n))

/-- The induced simple graph on the surviving labels. -/
def survivors (H : Graph n) (W : Finset (Vertex n)) : SimpleGraph W where
  Adj i j := (i.val < j.val ∧ (i.val, j.val) ∈ H) ∨ (j.val < i.val ∧ (j.val, i.val) ∈ H)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun i h => (lt_irrefl i.val) (h.elim And.left And.left)⟩

/-- Connectivity before and after any one deletion. -/
def survives (H : Graph n) : Prop :=
  ∀ W : Finset (Vertex n), n ≤ #W → (survivors H W).Connected

/-- Spatial coordinate with vertex zero pinned at the origin. -/
def coord (x : Positions n) (i : Vertex n) (k : Fin 3) : ℝ :=
  Fin.cases 0 (fun j => x (j,k)) i

/-- Displacement along an oriented edge. -/
def delta (x : Positions n) (e : Edge n) (k : Fin 3) :=
  coord x e.1 k - coord x e.2 k

/-- Open Euclidean cutoff on all edges. -/
def region (H : Graph n) (r : ℝ) : Set (Positions n) :=
  {x | ∀ e ∈ H, ∑ k, delta x e k ^ 2 < r ^ 2}

/-- Absolute pinned integral before division by excluded volume. -/
def integral (H : Graph n) : ℝ := volume.real (region H 1)

/-- Prefactor converting the unsigned labelled volume sum to the normalized contribution. -/
def factor (n : ℕ) : ℝ := n / ((Nat.factorial (n + 1) : ℝ) * V ^ n)

/-- Normalized contribution at order n+1. -/
def contribution (n m : ℕ) : ℝ :=
  factor n * ∑ H ∈ stars n m, integral H

/-- The signed part of the virial coefficient at diameter a and order n+1. -/
def virial (n m : ℕ) (a : ℝ) : ℝ :=
  -(n : ℝ) / Nat.factorial (n+1) *
    ∑ H ∈ ((bonds n).powersetCard m).filter survives,
      (-1 : ℝ)^#H * volume.real (region H a)

/-- Grid of integral coordinate vectors scaled by the mesh. -/
def grid (n : ℕ) (h : ℝ) : Finset (Lattice n) :=
  let B : ℤ := ⌈(n : ℝ) / h⌉₊
  Fintype.piFinset (fun _ => Icc (-B) B)

/-- Physical position of the lower corner of a cell. -/
def point (h : ℝ) (q : Lattice n) : Positions n := fun i => h * q i

/-- Half-open cell anchored at a grid point. -/
def tile (h : ℝ) (q : Lattice n) : Set (Positions n) :=
  Set.univ.pi fun i => Set.Ico (point h q i) (point h q i + h)

/-- Componentwise floor coordinates. -/
def index (h : ℝ) (x : Positions n) : Lattice n := fun i => ⌊x i / h⌋

/-- Pairs on which the unit cutoff holds. -/
def available (x : Positions n) : Graph n :=
  (bonds n).filter fun e => ∑ k, delta x e k ^ 2 < (1 : ℝ) ^ 2

/-- Number of m-subsets meeting every cut, by inclusion-exclusion. -/
def cutCount {E : Type} [DecidableEq E] (A : Finset E) (D : Finset (Finset E)) (m : ℕ) : ℤ :=
  ∑ S ∈ D.powerset,
    (-1) ^ #S * (Nat.choose #(A \ S.biUnion id) m : ℤ)

/-- Finite relative equivalent at mesh h. -/
def meshSum (n m : ℕ) (h : ℝ) : ℝ :=
  factor n * (h ^ (3*n) *
    ∑ q ∈ grid n h, (cutCount (available (point h q)) (cuts n) m : ℝ))

/-- A mesh for a uniform relative error at most 1/(n+1). -/
def spacing (n : ℕ) : ℝ := 1 / (12 * ((n : ℝ) + 1)^2)

end

end SphereContributions
