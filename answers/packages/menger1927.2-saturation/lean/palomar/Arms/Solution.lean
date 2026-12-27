module

public import Arms.Access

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

theorem reserve {X : Type} [TopologicalSpace X] {p : X} {E F : Set X}
    (n : ℕ) (e : E ∈ 𝓝 p) (sub : F ⊆ E) {m : ℕ} (f : Few F m) :
    ∃ D ∈ 𝓝 p, Reserved p n E F D := by
  exact Arms.reserve n e sub f

theorem preserve {X : Type} [TopologicalSpace X] {p : X}
    {n : ℕ} {E J : Fin n → Set X} {D : Set X} {a : Fin n → X}
    (cov : ∀ i, IsClosed (E i) ∧ IsClosed (J i) ∧ E i ∪ J i = univ ∧ p ∉ J i)
    (sep : ∀ i j, i ≠ j → Disjoint (E i ∩ J i) (E j ∩ J j))
    (res : ∀ i, Reserved p n (E i) (E i ∩ J i) D)
    (out : ∀ i j, a i ∈ J j)
    (C : Fin n → Set X) (link : ∀ i, IsPreconnected (C i) ∧ a i ∈ C i ∧ (C i ∩ D).Nonempty)
    (dis : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (T : Finset X) (small : T.card < n) (L R : Set X) (cut : Split p univ T L R) :
    ∃ i, a i ∉ R := by
  exact Arms.preserve cov sep res out C link dis T small L R cut

theorem trim {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
    {p : X} {V : ℕ → Set X} (h : Chain p V) :
    ∃ A ⊆ insert p (⋃ j, V j), Endpoint p A := by
  exact Arms.trim h

theorem fromChains {X : Type} [MetricSpace X] [LocallyConnectedSpace X] {p : X}
    (o : Prop) {n : ℕ} (hn : 2 ≤ n) {V : Fin n → ℕ → Set X}
    (h : ∀ i, Chain p (V i)) (d : ∀ i j, i ≠ j → Disjoint (⋃ k, V i k) (⋃ k, V j k)) :
    ∃ B : Fin n → Set X, Saturated o p B := by
  exact Arms.fromChains o hn h d

theorem access {X : Type} [MetricSpace X] [LocallyConnectedSpace X] {p : X}
    {G B : Set X} (h : Approach p G B) :
    ∃ V, Chain p V ∧ (⋃ k, V k) ⊆ G := by
  exact Arms.access h

theorem fromTubes {X : Type} [MetricSpace X] [LocallyConnectedSpace X] {p : X}
    (o : Prop) {n : ℕ} (hn : 2 ≤ n) {G B : Fin n → Set X}
    (h : ∀ i, Approach p (G i) (B i)) (d : ∀ i j, i ≠ j → Disjoint (G i) (G j)) :
    ∃ A : Fin n → Set X, Saturated o p A := by
  exact Arms.fromTubes o hn h d

end ArmsChallenge
