module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Tactic.Linarith

@[expose] public section
open Set Function Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Arms

variable {X : Type} [TopologicalSpace X]

/-- Ambient representatives of the relative frontier of A ∩ U in A. -/
def rim (A U : Set X) : Set X :=
  A ∩ closure (A ∩ U) ∩ closure (A \ U)

/-- Ambient neighborhoods, with openness required when o holds. -/
def allowed (o : Prop) (p : X) (U : Set X) : Prop :=
  U ∈ 𝓝 p ∧ (o → IsOpen U)

/-- Exact branching order one in A. -/
def Simple (o : Prop) (p : X) (A : Set X) : Prop :=
  p ∈ A ∧
  (∃ O ∈ 𝓝 p, ∀ U, allowed o p U → U ⊆ O → (rim A U).Nonempty) ∧
  ∀ O ∈ 𝓝 p, ∃ U, allowed o p U ∧ U ⊆ O ∧ IsPreconnected (rim A U)

/-- The arms meet only at the distinguished point. -/
def Family (o : Prop) (p : X) {n : ℕ} (A : Fin n → Set X) : Prop :=
  (∀ i, Simple o p (A i)) ∧
  ∀ i j, i ≠ j → ∀ x ∈ A i, x ∈ A j → x = p

/-- Joint maximality for enlargement of the arms inside X. -/
def Saturated (o : Prop) (p : X) {n : ℕ} (A : Fin n → Set X) : Prop :=
  Family o p A ∧ ∀ B, Family o p B → A ≤ B → B ≤ A

/-- Continuous injective arcs with only the initial point in common. -/
def Fan (p : X) {n : ℕ} (a : Fin n → unitInterval → X) : Prop :=
  (∀ i, Continuous (a i) ∧ Injective (a i) ∧ a i 0 = p) ∧
    ∀ i j, i ≠ j → ∀ t u, a i t = a j u → a i t = p

/-- Cover by at most n connected pieces. Empty pieces are permitted. -/
def Few (A : Set X) (n : ℕ) : Prop :=
  ∃ F : Fin n → Set X, (∀ i, IsPreconnected (F i)) ∧ A = ⋃ i, F i

/-- The eventual lower bound on the number of frontier components inside O. -/
def Floor (o : Prop) (p : X) (n : ℕ) (O : Set X) : Prop :=
  ∀ U, allowed o p U → U ⊆ O → ∀ m, Few (frontier U) m → n ≤ m

/-- Exact branching order n at p in the ambient space. -/
def At (o : Prop) (p : X) (n : ℕ) : Prop :=
  (∃ O ∈ 𝓝 p, Floor o p n O) ∧
  ∀ O ∈ 𝓝 p, ∃ U, allowed o p U ∧ U ⊆ O ∧ Few (frontier U) n

/-- Points lie in the same chamber if they lie in a common connected subset of O away from p. -/
def Chamber (p : X) (O : Set X) (x : X) : Set X :=
  connectedComponentIn (O \ {p}) x

/-- A closed separation of E after deleting T, with p on the left.
Deleted points belong to both closed sides. -/
structure Split (p : X) (E : Set X) (T : Finset X) (L R : Set X) : Prop where
  left : IsClosed L
  right : IsClosed R
  cover : L ∪ R = E
  overlap : L ∩ R = T
  base : p ∈ L
  away : p ∉ R

/-- Every small cut in E missing the interface F has a replacement
of no greater size, agreeing on F and keeping D on the root side. -/
def Reserved (p : X) (n : ℕ) (E F D : Set X) : Prop :=
  ∀ T : Finset X, T.card < n → Disjoint F (T : Set X) →
    ∀ L R, Split p E T L R →
    ∃ (S : Finset X) (A B : Set X), S.card ≤ T.card ∧ Split p E S A B ∧
      F ∩ A = F ∩ L ∧ F ∩ B = F ∩ R ∧ D ⊆ A ∧ Disjoint D B

/-- Consecutive open links touch, nonconsecutive closures are disjoint,
and all links approach p without any single closure containing p. -/
def Chain (p : X) (V : ℕ → Set X) : Prop :=
  (∀ k, IsOpen (V k) ∧ IsConnected (V k) ∧ p ∉ closure (V k)) ∧
  (∀ k, (V k ∩ V (k + 1)).Nonempty) ∧
  (∀ i j, i + 1 < j → Disjoint (closure (V i)) (closure (V j))) ∧
  ∀ O ∈ 𝓝 p, ∃ m, ∀ k, m ≤ k → V k ⊆ O

/-- A connected seed with arbitrarily small open neighborhoods whose
relative frontier consists of exactly one point. -/
def Endpoint (p : X) (A : Set X) : Prop :=
  p ∈ A ∧ IsConnected A ∧
    ∀ O ∈ 𝓝 p, ∃ U, IsOpen U ∧ p ∈ U ∧ U ⊆ O ∧ ∃ x, rim A U = {x}

/-- A connected set approaches the point inside an open tube. At
arbitrarily small scales a finite family of connected pieces within
the tube covers the trace of the frontier on the set. -/
def Approach (p : X) (G B : Set X) : Prop :=
  IsOpen G ∧ p ∉ G ∧ B ⊆ G ∧ IsConnected B ∧ p ∈ closure B ∧
    ∀ O ∈ 𝓝 p, ∃ W ∈ 𝓝 p, IsOpen W ∧ closure W ⊆ O ∧
      ∃ (m : ℕ) (K : Fin m → Set X), (∀ i, IsPreconnected (K i) ∧ K i ⊆ G ∩ O) ∧
        B ∩ frontier W ⊆ ⋃ i, K i

end Arms
-- END SHARED DEFINITIONS
