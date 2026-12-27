module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Embedding in the tetrahedral curve

A compact metric space embeds in the tetrahedral curve precisely
when finite samples admit compatible comparisons of dyadic
prefixes at every prescribed finite set of scales, with one
common choice of scale bounds. Disjoint connected rows and
disjoint connected columns meeting across the two families
give an obstruction.
-/

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Tetrix

abbrev Letter := Fin 4
abbrev Address := ℕ → Letter
abbrev Point := Letter → ℝ

/-- Edge length as a fraction of the original edge length at depth k. -/
def radius (k : ℕ) : ℝ := (1 / 2 : ℝ)^k

/-- Barycentric offset given by the first k letters. -/
def offset (k : ℕ) (u : Address) (i : Letter) : ℝ :=
  ∑ j ∈ Finset.range k, if u j = i then radius (j+1) else 0

/-- A closed solid tetrahedron in the affine hyperplane of coordinate sum one. -/
def cell (k : ℕ) (u : Address) : Set Point :=
  {x | (∑ i, x i) = 1 ∧ ∀ i, offset k u i ≤ x i}

/-- The union of the retained tetrahedra after k steps. -/
def stage (k : ℕ) : Set Point := ⋃ u, cell k u

/-- The corner construction in barycentric coordinates. -/
def tetrahedron : Set Point := ⋂ k, stage k

/-- The homothety about corner i with ratio one half. -/
def corner (i : Letter) (x : Point) : Point :=
  fun j => (x j + if i = j then 1 else 0) / 2

/-- A finite comparison of word prefixes using dyadic coordinates. -/
def Near (k : ℕ) (u v : Address) : Prop :=
  ∀ i, |offset k u i - offset k v i| ≤ 2 * radius k

variable {X : Type} [MetricSpace X]

/-- A pair of colors respects the chosen scale in both directions. -/
def Fits (r : ℕ → ℕ) (k : ℕ) (x y : X) (u v : Address) : Prop :=
  (dist x y < radius (r k) → Near k u v) ∧
    (Near (r k) u v → dist x y ≤ radius k)

/-- Every finite sample can be colored through any finite range of scales.
Only prefixes through the tested depths are used. -/
def Tests (X : Type) [MetricSpace X] : Prop :=
  ∃ r : ℕ → ℕ, ∀ (m : ℕ) (S : Finset X), ∃ c : X → Address,
    ∀ x ∈ S, ∀ y ∈ S, ∀ k ≤ m, Fits r k x y (c x) (c y)

/-- A homeomorphism onto a subspace of the tetrahedral curve. -/
def Embeds (X : Type) [MetricSpace X] : Prop :=
  ∃ f : X → Point, Topology.IsEmbedding f ∧ ∀ x, f x ∈ tetrahedron

end Tetrix
-- END SHARED DEFINITIONS

open Tetrix
open scoped Classical

namespace TetrixChallenge

theorem construction (k : ℕ) :
    stage 0 = {x : Point | (∑ i, x i) = 1 ∧ ∀ i, 0 ≤ x i} ∧
      stage (k+1) = ⋃ i, corner i '' stage k := by sorry

theorem locate (k : ℕ) (u : Address) {x y : Point}
    (a : x ∈ cell k u) (b : y ∈ cell k u) : dist x y ≤ radius k := by sorry

theorem coding (u : Address) : ∃! x : Point, ∀ k, x ∈ cell k u := by sorry

theorem coherent (x : Point) :
    x ∈ tetrahedron ↔ ∃ u : Address, ∀ k, x ∈ cell k u := by sorry

theorem compare (k : ℕ) {u v : Address} {x y : Point}
    (a : x ∈ cell k u) (b : y ∈ cell k v) :
    (dist x y ≤ radius k → Near k u v) ∧ (Near k u v → dist x y ≤ 3 * radius k) := by sorry

theorem finitePrefix {X : Type} [MetricSpace X] (r : ℕ → ℕ) (k : ℕ) (x y : X)
    {u v s t : Address} (a : ∀ j < max k (r k), u j = s j)
    (b : ∀ j < max k (r k), v j = t j) : Fits r k x y u v ↔ Fits r k x y s t := by sorry

theorem compactColoring {X : Type} [MetricSpace X] (h : Tests X) :
    ∃ (r : ℕ → ℕ) (c : X → Address), ∀ x y k, Fits r k x y (c x) (c y) := by sorry

theorem criterion (X : Type) [MetricSpace X] [CompactSpace X] :
    Embeds X ↔ Tests X := by sorry

theorem overlap {k : ℕ} {u v : Address} {x : Point} (a : x ∈ cell k u)
    (b : x ∈ cell k v) (ne : cell k u ≠ cell k v) :
    ∃ i : Letter, ∀ j, x j = offset k u j + if i = j then radius k else 0 := by sorry

theorem grid {n : ℕ} (R C : Fin n → Set Point)
    (rows : ∀ i, IsCompact (R i) ∧ IsConnected (R i) ∧ R i ⊆ tetrahedron)
    (cols : ∀ i, IsCompact (C i) ∧ IsConnected (C i) ∧ C i ⊆ tetrahedron)
    (rd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (cd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hit : ∀ i j, (R i ∩ C j).Nonempty) : n ≤ 10 := by sorry

theorem assemble {X : Type} [MetricSpace X] [CompactSpace X] (r : ℕ → X → X)
    (g : ℕ → X → Point) (δ : ℕ → ℝ) (near : ∀ x, Filter.Tendsto (fun m => r m x) Filter.atTop (𝓝 x))
    (cont : ∀ m, Continuous (g m)) (img : ∀ m x, g m x ∈ tetrahedron)
    (pos : ∀ m, 0 < δ m ∧ δ m ≤ 1)
    (sep : ∀ m x y, radius m ≤ dist (r m x) (r m y) → δ m ≤ dist (g m x) (g m y))
    (inc : ∀ j m, j ≤ m → ∀ x, dist (g (m+1) x) (g m x) ≤ radius (m+3) * δ j) :
    ∃ f : X → Point, Topology.IsEmbedding f ∧ (∀ x, f x ∈ tetrahedron) ∧
      TendstoUniformly g f Filter.atTop := by sorry

end TetrixChallenge
