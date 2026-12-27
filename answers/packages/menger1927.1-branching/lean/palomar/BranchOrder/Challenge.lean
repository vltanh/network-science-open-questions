module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Tactic.Linarith

/-!
# Boundary components and stars of arcs

For each positive integer, a connected locally connected separable metric
space realizes that branching order at a distinguished point and order one
elsewhere. The compact connected subsets through the point can be prescribed
using a pointed connected locally connected separable metric space. In
particular the ambient space can contain no arc anywhere.
-/

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace BranchOrder

variable {X : Type} [TopologicalSpace X]

/-- The boundary components can be numbered with n labels. -/
def Few (s : Set X) (n : ℕ) : Prop :=
  Nonempty (ConnectedComponents s ↪ Fin n)

/-- Arbitrarily small neighborhoods with bounded component count on the frontier. -/
def AtMost (p : X) (n : ℕ) : Prop :=
  ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ Few (frontier U) n

/-- Exact branching order at p. -/
def At (p : X) (n : ℕ) : Prop :=
  AtMost p n ∧ ∀ m, AtMost p m → n ≤ m

/-- A stronger upper witness using open connected neighborhoods. -/
def OpenWitness (p : X) (n : ℕ) : Prop :=
  ∀ O ∈ 𝓝 p, ∃ U ⊆ O, IsOpen U ∧ p ∈ U ∧ IsConnected U ∧ Few (frontier U) n

/-- A neighborhood basis of connected open sets with nonempty connected frontier. -/
def SmallRims (X : Type) [TopologicalSpace X] : Prop :=
  ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ⊆ O, IsOpen U ∧ p ∈ U ∧ IsConnected U ∧ IsConnected (frontier U)

/-- Continuous injective arms have a common initial point and are otherwise disjoint. -/
def HasFan (p : X) (n : ℕ) : Prop :=
  ∃ a : Fin n → unitInterval → X, (∀ i, Continuous (a i) ∧ Injective (a i) ∧ a i 0 = p) ∧
    ∀ i j, i ≠ j → ∀ t u, a i t = a j u → a i t = p

/-- Both colors meet every closed uncountable subset of the plane. -/
def Bernstein (B : Set (ℝ × ℝ)) : Prop :=
  ∀ s : Set (ℝ × ℝ), IsClosed s → ¬ s.Countable → (s ∩ B).Nonempty ∧ (s ∩ Bᶜ).Nonempty

/-- Finite bouquet in the product, with at most one coordinate away from the base point. -/
abbrev Bouquet {ι : Type} {F : ι → Type} (o : ∀ i, F i) :=
  {x : ∀ i, F i // ∃ i, ∀ j, j ≠ i → x j = o j}

/-- The common vertex of the bouquet. -/
def vertex {ι : Type} [Nonempty ι] {F : ι → Type} (o : ∀ i, F i) : Bouquet o :=
  ⟨o, ⟨Classical.arbitrary ι, fun _ _ => rfl⟩⟩

/-- The branch counts at the distinguished point and everywhere else. -/
def Profile (p : X) (n : ℕ) : Prop :=
  (At p n ∧ OpenWitness p n) ∧ ∀ x : X, x ≠ p → At x 1 ∧ OpenWitness x 1

/-- The distinguished copy of Z contains all subcontinua through p.
The projection is injective on each compact connected subset of X. -/
def Preserves {Z : Type} [TopologicalSpace Z] (p : X) (z : Z) (f : Z → X) (r : X → Z) : Prop :=
  Continuous f ∧ Continuous r ∧ LeftInverse r f ∧ f z = p ∧
    ∀ K : Set X, IsCompact K → IsPreconnected K →
      InjOn r K ∧ (p ∈ K → K ⊆ range f)

end BranchOrder
-- END SHARED DEFINITIONS

open BranchOrder
open scoped Classical

namespace BranchOrderChallenge

theorem components {X : Type} [TopologicalSpace X] (s : Set X) (n : ℕ) :
    Few s n ↔ ∃ U : Fin n → Set X, (∀ i, IsPreconnected (U i)) ∧ s = ⋃ i, U i := by sorry

theorem finite_rims {X : Type} [TopologicalSpace X] [T3Space X] [ConnectedSpace X]
    (h : ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ ∃ n, Few (frontier U) n) :
    LocallyConnectedSpace X := by sorry

theorem point_bound {X : Type} [TopologicalSpace X] {p : X} {n : ℕ} (h : At p n)
    (m : ℕ) (small : ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ Nonempty (frontier U ↪ Fin m)) :
    n ≤ m := by sorry

theorem plane : ∃ B : Set (ℝ × ℝ), Bernstein B := by sorry

theorem traces {B : Set (ℝ × ℝ)} (h : Bernstein B) :
    Nontrivial B ∧ ConnectedSpace B ∧ LocallyConnectedSpace B ∧
      ∀ K : Set B, IsCompact K → K.Countable := by sorry

theorem product_rims (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] [Nontrivial X] [Nontrivial Y]
    [ConnectedSpace X] [ConnectedSpace Y] [LocallyConnectedSpace X] [LocallyConnectedSpace Y] :
    SmallRims (X × Y) := by sorry

theorem bouquet_profile {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → Type}
    [∀ i, TopologicalSpace (F i)] [∀ i, T3Space (F i)] [∀ i, ConnectedSpace (F i)]
    [∀ i, Nontrivial (F i)] (o : ∀ i, F i) (rim : ∀ i, SmallRims (F i)) :
    ConnectedSpace (Bouquet o) ∧ LocallyConnectedSpace (Bouquet o) ∧
      Profile (vertex o) (Fintype.card ι) := by sorry

theorem fan_equiv {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {p : X} {z : Z} {f : Z → X} {r : X → Z} (h : Preserves p z f r) (k : ℕ) :
    HasFan p k ↔ HasFan z k := by sorry

theorem realize (Z : Type) [MetricSpace Z] [SecondCountableTopology Z]
    [ConnectedSpace Z] [LocallyConnectedSpace Z] (z : Z) (n : ℕ) :
    ∃ (X : Type) (_ : MetricSpace X), SecondCountableTopology X ∧
      ConnectedSpace X ∧ LocallyConnectedSpace X ∧
      ∃ (p : X) (f : Z → X) (r : X → Z), Profile p (n + 1) ∧ Preserves p z f r ∧
        ∀ k, HasFan p k ↔ HasFan z k := by sorry

theorem counterexample (n : ℕ) :
    ∃ (X : Type) (_ : MetricSpace X), SecondCountableTopology X ∧
      ConnectedSpace X ∧ LocallyConnectedSpace X ∧ ∃ p : X, Profile p (n + 1) ∧
        (∀ K : Set X, IsCompact K → IsPreconnected K → K.Subsingleton) ∧
        ∀ x : X, ∀ k : ℕ, 0 < k → ¬ HasFan x k := by sorry

theorem component_rims {X : Type} [TopologicalSpace X] [T3Space X]
    (h : ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ ∃ n, Few (frontier U) n) (p : X) :
    LocallyConnectedSpace (connectedComponent p) := by sorry

theorem transfer {X : Type} [TopologicalSpace X] [T3Space X]
    [SecondCountableTopology X]
    (h : ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ ∃ n, Few (frontier U) n)
    (p : X) (n : ℕ) (hp : At p n) (m : ℕ)
    (small : ∀ O ∈ 𝓝 (⟨p, mem_connectedComponent⟩ : connectedComponent p),
      ∃ U ⊆ O, IsOpen U ∧ (⟨p, mem_connectedComponent⟩ : connectedComponent p) ∈ U ∧
        Nonempty (frontier U ↪ Fin m)) :
    n ≤ m := by sorry

theorem extension {X : Type} [TopologicalSpace X] [T3Space X]
    [SecondCountableTopology X]
    (h : ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ ∃ n, Few (frontier U) n)
    (C : Set X) (cuts : ∀ x ∉ C, ∃ D : Set X, IsClopen D ∧ C ⊆ D ∧ x ∉ D)
    {O : Set X} (op : IsOpen O) (U : Set C) (ou : IsOpen U)
    (sub : U ⊆ Subtype.val ⁻¹' O) :
    ∃ V ⊆ O, IsOpen V ∧ Subtype.val ⁻¹' V = U ∧ frontier V = Subtype.val '' frontier U := by sorry

theorem quasi {X : Type} [TopologicalSpace X] [T3Space X] [SecondCountableTopology X]
    (h : ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ ∃ n, Few (frontier U) n)
    (p : X) :
    connectedComponent p = ⋂ D : {D : Set X // IsClopen D ∧ p ∈ D}, D.val := by sorry

theorem independent (n k : ℕ) :
    ∃ (X : Type) (_ : MetricSpace X), SecondCountableTopology X ∧
      ConnectedSpace X ∧ LocallyConnectedSpace X ∧ ∃ p : X,
        Profile p (n + 1) ∧ ∀ j, HasFan p j ↔ j ≤ k := by sorry

end BranchOrderChallenge
