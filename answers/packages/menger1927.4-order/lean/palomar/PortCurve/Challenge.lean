module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-!
# Universal curves of order three

Order at most three permits moving cuts to a common set of exits
with a stronger bound at the exits themselves. Finite graph cuts
can be trimmed to a partition. A cylinder diagram on a compact
space of threads yields a metrizable quotient with controlled order.
A compatible drawing of a source in the diagram gives an embedding.
-/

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

open PortCurve
open scoped Classical

namespace PortCurveChallenge

theorem change {X : Type} [MetricSpace X] (p : X) (s O U : Set X) (h : Bound p 3)
    (sep : frontier s ∩ O ⊆ {p}) (u : U ∈ 𝓝 p) (small : U ⊆ O) :
    ∃ I t : Set X, IsClosed I ∧ I ⊆ U ∧ (frontier I).encard ≤ 2 ∧ Agree s t I ∧
      (frontier t ∩ O).Subsingleton ∧ frontier t ∩ O ⊆ interior I := by sorry

theorem move {X : Type} [MetricSpace X] (h : ∀ p : X, Bound p 3) (p : X) (s O : Set X)
    (op : IsOpen O) (sep : frontier s ∩ O ⊆ {p}) :
    ∃ t K : Set X, IsClosed K ∧ K ⊆ O ∧ Agree s t K ∧ (frontier t ∩ O).Subsingleton ∧
      ∀ x ∈ frontier t ∩ O, Bound x 2 := by sorry

theorem tidy {X : Type} [MetricSpace X] (h : ∀ p : X, Bound p 3) (s F : Set X)
    (cl : IsClosed F) (away : Disjoint (frontier s) F) {b : ℕ} (bd : (frontier s).encard ≤ b) :
    ∃ t : Set X, (∀ x ∈ F, x ∈ s ↔ x ∈ t) ∧ Disjoint (frontier t) F ∧
      (frontier t).encard ≤ b ∧ ∀ x ∈ frontier t, Bound x 2 := by sorry

theorem ordinary (X : Type) [MetricSpace X] (h : ∀ p : X, Bound p 3) : Admits X 3 := by sorry

theorem reaches {X : Type} [MetricSpace X] [ConnectedSpace X] (p : X) (A : Set X)
    (thin : (frontier A).Finite) (inCl : p ∈ closure A) (away : p ∉ A) :
    ∃ U ∈ 𝓝 p, ∀ W ∈ 𝓝 p, W ⊆ U → (frontier W ∩ A).Nonempty := by sorry

theorem directions {X : Type} [MetricSpace X] [ConnectedSpace X] (p : X)
    (A B C : Set X) (fa : (frontier A).Finite) (fb : (frontier B).Finite)
    (fc : (frontier C).Finite) (ab : Disjoint A B) (ac : Disjoint A C)
    (bc : Disjoint B C) (cl : p ∈ closure A ∩ closure B ∩ closure C)
    (out : p ∉ A ∪ B ∪ C) : ¬ Bound p 2 := by sorry

theorem collar {X : Type} [MetricSpace X] [ConnectedSpace X] (P C : Set X) (p : X)
    (regular : closure (interior C) = C) (cc : IsConnected C) (fin : (frontier C).Finite)
    (port : p ∈ frontier C) (fine : ∀ U ∈ 𝓝 p, ∃ W ∈ 𝓝 p, W ⊆ U ∧
      frontier W ⊆ P ∧ (frontier W).encard ≤ 2) (O : Set X) (o : O ∈ 𝓝 p) :
    ∃ q ∈ P, q ≠ p ∧ q ∈ interior C ∧ ∃ A B : Set X,
      IsClosed A ∧ IsClosed B ∧ IsConnected A ∧ IsConnected B ∧
      A ⊆ O ∧ A ∪ B = C ∧ A ∩ B = {q} ∧
      frontier A = {p,q} ∧ frontier B = (frontier C \ {p}) ∪ {q} := by sorry

theorem posimodular {V E : Type} [Fintype E] (e : E → V × V) (S T : Set V) :
    width e (S \ T) + width e (T \ S) ≤ width e S + width e T := by sorry

theorem trim {V E ι : Type} [Fintype E] [Finite V] [Fintype ι] (e : E → V × V)
    (b : ℕ) (S : ι → Set V) (h : ∀ i, width e (S i) ≤ b) :
    ∃ T : ι → Set V, (⋃ i, T i) = (⋃ i, S i) ∧ (∀ i, T i ⊆ S i ∧ width e (T i) ≤ b) ∧
      ∀ i j, i ≠ j → Disjoint (T i) (T j) := by sorry

theorem pairing {A : Type} [TopologicalSpace A] [T2Space A] (D : Diagram A) :
    Equivalence (Related D.touch) ∧
      ∀ x y z, Related D.touch x y → Related D.touch x z → x = y ∨ x = z ∨ y = z := by sorry

theorem host {A : Type} [TopologicalSpace A] [T2Space A] [CompactSpace A] [Nonempty A]
    (D : Diagram A) {b : ℕ} (hb : 2 ≤ b) (deg : Degrees D b) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (q : A → Y), CompactSpace Y ∧ ConnectedSpace Y ∧
      TopologicalSpace.MetrizableSpace Y ∧ Continuous q ∧ Surjective q ∧
      (∀ x y, q x = q y ↔ Related D.touch x y) ∧ Admits Y b := by sorry

theorem embed {A X Y : Type} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] (D : Diagram A)
    (F : Drawing D X) (q : A → Y) (c : Continuous q)
    (rel : ∀ x y, q x = q y ↔ Related D.touch x y) :
    ∃ f : X → Y, IsEmbedding f ∧ ∀ x a, (∀ n, x ∈ F.piece n a) → f x = q a := by sorry

theorem shrink_mesh {A X : Type} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X]
    [CompactSpace X] (D : Diagram A) (H : ℕ → A → Set X) (cl : ∀ n a, IsClosed (H n a))
    (fixed : ∀ n x y, y ∈ D.cell n x → H n y = H n x)
    (sub : ∀ n a, H (n+1) a ⊆ H n a) (single : ∀ a, (⋂ n, H n a).Subsingleton) :
    ∀ p, ∀ U ∈ 𝓝 p, ∃ m, ∀ n ≥ m, ∀ a, p ∈ H n a → H n a ⊆ U := by sorry

theorem inherited {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (e : IsEmbedding f) {b : ℕ} (h : Admits Y b) : Admits X b := by sorry

end PortCurveChallenge
