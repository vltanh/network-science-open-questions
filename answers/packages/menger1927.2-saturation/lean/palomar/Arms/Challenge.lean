module

public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Tactic.Linarith

/-!
# Maximal families of simply branched sets

For joint inclusion maximality any finite family with at least two arms
extends to a saturated family in a metric space. For arbitrary
neighborhoods the arms exist at points of positive finite branching order
in locally connected separable metric spaces.
-/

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

open Arms
open scoped Classical

namespace ArmsChallenge

theorem relative {X : Type} [TopologicalSpace X] (A U : Set X) :
    rim A U = Subtype.val '' frontier ((Subtype.val : A → X) ⁻¹' U) := by sorry

theorem maximal {X : Type} [TopologicalSpace X] [T2Space X] {p : X}
    {o : Prop} {n : ℕ} {A : Fin n → Set X} (hn : 0 < n) (h : Family o p A) :
    Saturated o p A ↔ ∀ x, ∃ i, x ∈ A i := by sorry

theorem extend {X : Type} [MetricSpace X] {p : X} {o : Prop}
    {n : ℕ} {A : Fin n → Set X} (hn : 2 ≤ n) (h : Family o p A) :
    ∃ B, A ≤ B ∧ Saturated o p B := by sorry

theorem fromFan {X : Type} [MetricSpace X] {p : X} (o : Prop)
    {n : ℕ} {a : Fin n → unitInterval → X} (hn : 2 ≤ n) (h : Fan p a) :
    ∃ B : Fin n → Set X, (∀ i, range (a i) ⊆ B i) ∧ Saturated o p B := by sorry

theorem singleton {X : Type} [TopologicalSpace X] {p : X} {o : Prop} (h : At o p 1) :
    Saturated o p (fun _ : Fin 1 => univ) := by sorry

theorem bridge {X : Type} [TopologicalSpace X] [RegularSpace X] [LocallyConnectedSpace X]
    {U : Set X} (u : IsOpen U) {x y : X} (hy : y ∈ connectedComponentIn U x) :
    ∃ K ⊆ U, IsClosed K ∧ IsConnected K ∧ x ∈ K ∧ y ∈ K := by sorry

theorem enlarge {X : Type} [MetricSpace X] [SecondCountableTopology X]
    {K : Set X} (c : IsConnected K) (cl : IsClosed K) (d : K.Nontrivial) (U : Set X) :
    ∃ V, V ⊆ U ∪ K ∧ U \ K ⊆ V ∧ frontier V = frontier U ∪ K := by sorry

theorem separation {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [LocallyConnectedSpace X] {p : X} {n : ℕ} {O U : Set X} {F : Fin n → Set X}
    (op : IsOpen O) (lo : Floor False p n O) (h : U ∈ 𝓝 p) (s : closure U ⊆ O)
    (c : ∀ i, IsPreconnected (F i)) (e : frontier U = ⋃ i, F i) :
    ∀ i j, i ≠ j → ∀ x ∈ F i, Disjoint (Chamber p O x) (F j) := by sorry

theorem chambers {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [LocallyConnectedSpace X] {p : X} {n : ℕ} (atp : At False p n)
    {O : Set X} (op : IsOpen O) (pc : p ∈ O) (c : IsPreconnected O)
    (lo : Floor False p n O) :
    ∃ x : Fin n → X, (∀ i, x i ∈ O \ {p}) ∧
      (∀ y ∈ O \ {p}, ∃! i, y ∈ Chamber p O (x i)) ∧
      Family False p (fun i => insert p (Chamber p O (x i))) := by sorry

theorem localSaturation {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [LocallyConnectedSpace X] {p : X} {n : ℕ} (hn : 0 < n) (h : At False p n) :
    ∃ B : Fin n → Set X, Saturated False p B := by sorry

theorem reserve {X : Type} [TopologicalSpace X] {p : X} {E F : Set X}
    (n : ℕ) (e : E ∈ 𝓝 p) (sub : F ⊆ E) {m : ℕ} (f : Few F m) :
    ∃ D ∈ 𝓝 p, Reserved p n E F D := by sorry

theorem preserve {X : Type} [TopologicalSpace X] {p : X}
    {n : ℕ} {E J : Fin n → Set X} {D : Set X} {a : Fin n → X}
    (cov : ∀ i, IsClosed (E i) ∧ IsClosed (J i) ∧ E i ∪ J i = univ ∧ p ∉ J i)
    (sep : ∀ i j, i ≠ j → Disjoint (E i ∩ J i) (E j ∩ J j))
    (res : ∀ i, Reserved p n (E i) (E i ∩ J i) D)
    (out : ∀ i j, a i ∈ J j)
    (C : Fin n → Set X) (link : ∀ i, IsPreconnected (C i) ∧ a i ∈ C i ∧ (C i ∩ D).Nonempty)
    (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (T : Finset X) (small : T.card < n) (L R : Set X) (cut : Split p univ T L R) :
    ∃ i, a i ∉ R := by sorry

theorem trim {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
    {p : X} {V : ℕ → Set X} (h : Chain p V) :
    ∃ A ⊆ insert p (⋃ j, V j), Endpoint p A := by sorry

theorem fromChains {X : Type} [MetricSpace X] [LocallyConnectedSpace X] {p : X}
    (o : Prop) {n : ℕ} (hn : 2 ≤ n) {V : Fin n → ℕ → Set X}
    (h : ∀ i, Chain p (V i)) (d : ∀ i j, i ≠ j → Disjoint (⋃ k, V i k) (⋃ k, V j k)) :
    ∃ B : Fin n → Set X, Saturated o p B := by sorry

theorem access {X : Type} [MetricSpace X] [LocallyConnectedSpace X] {p : X}
    {G B : Set X} (h : Approach p G B) :
    ∃ V, Chain p V ∧ (⋃ k, V k) ⊆ G := by sorry

theorem fromTubes {X : Type} [MetricSpace X] [LocallyConnectedSpace X] {p : X}
    (o : Prop) {n : ℕ} (hn : 2 ≤ n) {G B : Fin n → Set X}
    (h : ∀ i, Approach p (G i) (B i)) (d : ∀ i j, i ≠ j → Disjoint (G i) (G j)) :
    ∃ A : Fin n → Set X, Saturated o p A := by sorry

end ArmsChallenge
