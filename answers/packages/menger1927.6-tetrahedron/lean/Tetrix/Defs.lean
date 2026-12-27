module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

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
