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
