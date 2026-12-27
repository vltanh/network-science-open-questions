module

public import BranchOrder.Realize

public section
open Set Function Topology
open BranchOrder
open scoped Classical

namespace BranchOrderChallenge

theorem components {X : Type} [TopologicalSpace X] (s : Set X) (n : ℕ) :
    Few s n ↔ ∃ U : Fin n → Set X, (∀ i, IsPreconnected (U i)) ∧ s = ⋃ i, U i := by
  exact BranchOrder.components s n

theorem finite_rims {X : Type} [TopologicalSpace X] [T3Space X] [ConnectedSpace X]
    (h : ∀ p : X, ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ ∃ n, Few (frontier U) n) :
    LocallyConnectedSpace X := by
  exact BranchOrder.finite_rims h

theorem point_bound {X : Type} [TopologicalSpace X] {p : X} {n : ℕ} (h : At p n)
    (m : ℕ) (small : ∀ O ∈ 𝓝 p, ∃ U ∈ 𝓝 p, U ⊆ O ∧ Nonempty (frontier U ↪ Fin m)) :
    n ≤ m := by
  exact BranchOrder.point_bound h m small

theorem plane : ∃ B : Set (ℝ × ℝ), Bernstein B := by
  exact BranchOrder.plane

theorem traces {B : Set (ℝ × ℝ)} (h : Bernstein B) :
    Nontrivial B ∧ ConnectedSpace B ∧ LocallyConnectedSpace B ∧
      ∀ K : Set B, IsCompact K → K.Countable := by
  exact BranchOrder.traces h

theorem product_rims (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] [Nontrivial X] [Nontrivial Y]
    [ConnectedSpace X] [ConnectedSpace Y] [LocallyConnectedSpace X] [LocallyConnectedSpace Y] :
    SmallRims (X × Y) := by
  exact BranchOrder.product_rims X Y

theorem bouquet_profile {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → Type}
    [∀ i, TopologicalSpace (F i)] [∀ i, T3Space (F i)] [∀ i, ConnectedSpace (F i)]
    [∀ i, Nontrivial (F i)] (o : ∀ i, F i) (rim : ∀ i, SmallRims (F i)) :
    ConnectedSpace (Bouquet o) ∧ LocallyConnectedSpace (Bouquet o) ∧
      Profile (vertex o) (Fintype.card ι) := by
  exact BranchOrder.bouquet_profile o rim

theorem fan_equiv {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {p : X} {z : Z} {f : Z → X} {r : X → Z} (h : Preserves p z f r) (k : ℕ) :
    HasFan p k ↔ HasFan z k := by
  exact BranchOrder.fan_equiv h k

theorem realize (Z : Type) [MetricSpace Z] [SecondCountableTopology Z]
    [ConnectedSpace Z] [LocallyConnectedSpace Z] (z : Z) (n : ℕ) :
    ∃ (X : Type) (_ : MetricSpace X), SecondCountableTopology X ∧
      ConnectedSpace X ∧ LocallyConnectedSpace X ∧
      ∃ (p : X) (f : Z → X) (r : X → Z), Profile p (n + 1) ∧ Preserves p z f r ∧
        ∀ k, HasFan p k ↔ HasFan z k := by
  exact BranchOrder.realize Z z n

theorem counterexample (n : ℕ) :
    ∃ (X : Type) (_ : MetricSpace X), SecondCountableTopology X ∧
      ConnectedSpace X ∧ LocallyConnectedSpace X ∧ ∃ p : X, Profile p (n + 1) ∧
        (∀ K : Set X, IsCompact K → IsPreconnected K → K.Subsingleton) ∧
        ∀ x : X, ∀ k : ℕ, 0 < k → ¬ HasFan x k := by
  exact BranchOrder.counterexample n

end BranchOrderChallenge
