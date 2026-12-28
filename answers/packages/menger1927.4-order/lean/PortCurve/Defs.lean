module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace PortCurve

variable {X : Type} [TopologicalSpace X]

/-- Ordinary point order, allowing an arbitrary neighborhood and counting its frontier. -/
def Bound (p : X) (b : ℕ) : Prop :=
  ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ (frontier U).encard ≤ b

/-- The same set supplies all exits, with the stronger bound two at its own points. -/
def Admits (X : Type) [TopologicalSpace X] (b : ℕ) : Prop :=
  ∃ P : Set X, ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ frontier U ⊆ P ∧
    (frontier U).encard ≤ b ∧ (p ∈ P → (frontier U).encard ≤ 2)

/-- Outside a prescribed region the point assignments agree. -/
def Agree (U V K : Set X) : Prop :=
  ∀ x ∉ K, x ∈ U ↔ x ∈ V

/-- An edge crosses a set if its ends are on opposite sides. -/
def crosses {V : Type} (S : Set V) (a : V × V) : Prop :=
  ¬ (a.1 ∈ S ↔ a.2 ∈ S)

/-- Distinct edge labels allow parallel edges. -/
def width {V E : Type} [Fintype E] (e : E → V × V) (S : Set V) : ℕ :=
  ∑ i : E, if crosses S (e i) then 1 else 0

variable {A : Type} [TopologicalSpace A]

/-- Two threads lie together or in adjacent vertices at every level. -/
def Related (R : ℕ → A → A → Prop) (x y : A) : Prop :=
  ∀ n, R n x y

/-- A cylinder system on threads. The step condition records that a child
vertex receives at most one old edge. The lift condition realizes each
adjacency by threads that continue to meet. -/
structure Diagram (A : Type) [TopologicalSpace A] where
  cell : ℕ → A → Set A
  touch : ℕ → A → A → Prop
  center : ∀ n x, x ∈ cell n x
  part : ∀ n x y, y ∈ cell n x → cell n y = cell n x
  clopen : ∀ n x, IsClopen (cell n x)
  refine : ∀ n x, cell (n+1) x ⊆ cell n x
  basis : ∀ x, ∀ U ∈ 𝓝 x, ∃ n, cell n x ⊆ U
  refl : ∀ n x, touch n x x
  symm : ∀ n x y, touch n x y → touch n y x
  project : ∀ n x y, touch (n+1) x y → touch n x y
  respects : ∀ n x y u v, u ∈ cell n x → v ∈ cell n y → touch n u v → touch n x y
  step : ∀ n x y z, touch (n+1) x y → touch (n+1) x z →
    y ∈ cell n x ∨ z ∈ cell n x ∨ z ∈ cell n y
  lift : ∀ n x y, touch n x y → ∃ u ∈ cell n x, ∃ v ∈ cell n y, Related touch u v
  connect : ∀ n (S : Set A), S.Nonempty → (∀ x ∈ S, ∀ y, touch n x y → y ∈ S) → S = univ

/-- Endpoints of identifications that cross a block of threads. -/
def Exits (D : Diagram A) (S : Set A) : Set A :=
  {x | x ∈ S ∧ ∃ y ∉ S, Related D.touch x y}

/-- The incidence bound for every vertex and the two exits after collar steps. -/
def Degrees (D : Diagram A) (b : ℕ) : Prop :=
  (∀ n x, (Exits D (D.cell n x)).encard ≤ b) ∧
    ∀ x y, Related D.touch x y → x ≠ y → ∀ m : ℕ, ∃ n ≥ m,
      (Exits D (D.cell n x ∪ D.cell n y)).encard ≤ 2

/-- Closed source pieces indexed by host vertices, empty for unused vertices.
Contact at the following level must be supported in the current source graph. -/
structure Drawing (D : Diagram A) (X : Type) [TopologicalSpace X] where
  piece : ℕ → A → Set X
  closed : ∀ n x, IsClosed (piece n x)
  constant : ∀ n x y, y ∈ D.cell n x → piece n y = piece n x
  nested : ∀ n x, piece (n+1) x ⊆ piece n x
  cover : ∀ n p, ∃ x, p ∈ piece n x
  mesh : ∀ p, ∀ U ∈ 𝓝 p, ∃ m, ∀ n ≥ m, ∀ x, p ∈ piece n x → piece n x ⊆ U
  contact : ∀ n x y, (piece n x ∩ piece n y).Nonempty → D.touch n x y
  honest : ∀ n x y, (piece (n+1) x).Nonempty → (piece (n+1) y).Nonempty →
    D.touch (n+1) x y → (piece n x ∩ piece n y).Nonempty

end PortCurve
-- END SHARED DEFINITIONS
