module

public import Arms.Chambers

public section
open Set Function Topology
open Arms
open scoped Classical

namespace ArmsChallenge

theorem relative {X : Type} [TopologicalSpace X] (A U : Set X) :
    rim A U = Subtype.val '' frontier ((Subtype.val : A → X) ⁻¹' U) := by
  exact Arms.relative A U

theorem maximal {X : Type} [TopologicalSpace X] [T2Space X] {p : X}
    {o : Prop} {n : ℕ} {A : Fin n → Set X} (hn : 0 < n) (h : Family o p A) :
    Saturated o p A ↔ ∀ x, ∃ i, x ∈ A i := by
  exact Arms.maximal hn h

theorem extend {X : Type} [MetricSpace X] {p : X} {o : Prop}
    {n : ℕ} {A : Fin n → Set X} (hn : 2 ≤ n) (h : Family o p A) :
    ∃ B, A ≤ B ∧ Saturated o p B := by
  exact Arms.extend hn h

theorem fromFan {X : Type} [MetricSpace X] {p : X} (o : Prop)
    {n : ℕ} {a : Fin n → unitInterval → X} (hn : 2 ≤ n) (h : Fan p a) :
    ∃ B : Fin n → Set X, (∀ i, range (a i) ⊆ B i) ∧ Saturated o p B := by
  exact Arms.fromFan o hn h

theorem singleton {X : Type} [TopologicalSpace X] {p : X} {o : Prop} (h : At o p 1) :
    Saturated o p (fun _ : Fin 1 => univ) := by
  exact Arms.singleton h

theorem bridge {X : Type} [TopologicalSpace X] [RegularSpace X] [LocallyConnectedSpace X]
    {U : Set X} (u : IsOpen U) {x y : X} (hy : y ∈ connectedComponentIn U x) :
    ∃ K ⊆ U, IsClosed K ∧ IsConnected K ∧ x ∈ K ∧ y ∈ K := by
  exact Arms.bridge u hy

theorem enlarge {X : Type} [MetricSpace X] [SecondCountableTopology X]
    {K : Set X} (c : IsConnected K) (cl : IsClosed K) (d : K.Nontrivial) (U : Set X) :
    ∃ V, V ⊆ U ∪ K ∧ U \ K ⊆ V ∧ frontier V = frontier U ∪ K := by
  exact Arms.enlarge c cl d U

theorem separation {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [LocallyConnectedSpace X] {p : X} {n : ℕ} {O U : Set X} {F : Fin n → Set X}
    (op : IsOpen O) (lo : Floor False p n O) (h : U ∈ 𝓝 p) (s : closure U ⊆ O)
    (c : ∀ i, IsPreconnected (F i)) (e : frontier U = ⋃ i, F i) :
    ∀ i j, i ≠ j → ∀ x ∈ F i, Disjoint (Chamber p O x) (F j) := by
  exact Arms.separation op lo h s c e

theorem chambers {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [LocallyConnectedSpace X] {p : X} {n : ℕ} (atp : At False p n)
    {O : Set X} (op : IsOpen O) (pc : p ∈ O) (c : IsPreconnected O)
    (lo : Floor False p n O) :
    ∃ x : Fin n → X, (∀ i, x i ∈ O \ {p}) ∧
      (∀ y ∈ O \ {p}, ∃! i, y ∈ Chamber p O (x i)) ∧
      Family False p (fun i => insert p (Chamber p O (x i))) := by
  exact Arms.chambers atp op pc c lo

theorem localSaturation {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [LocallyConnectedSpace X] {p : X} {n : ℕ} (hn : 0 < n) (h : At False p n) :
    ∃ B : Fin n → Set X, Saturated False p B := by
  exact Arms.localSaturation hn h

end ArmsChallenge
