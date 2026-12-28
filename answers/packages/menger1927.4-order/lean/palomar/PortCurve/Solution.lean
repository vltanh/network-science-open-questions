module

public import PortCurve.Mesh

public section
open Set Function Topology
open PortCurve
open scoped Classical

namespace PortCurveChallenge

theorem change {X : Type} [MetricSpace X] (p : X) (s O U : Set X) (h : Bound p 3)
    (sep : frontier s ∩ O ⊆ {p}) (u : U ∈ 𝓝 p) (small : U ⊆ O) :
    ∃ I t : Set X, IsClosed I ∧ I ⊆ U ∧ (frontier I).encard ≤ 2 ∧ Agree s t I ∧
      (frontier t ∩ O).Subsingleton ∧ frontier t ∩ O ⊆ interior I := by
  exact PortCurve.change p s O U h sep u small

theorem move {X : Type} [MetricSpace X] (h : ∀ p : X, Bound p 3) (p : X) (s O : Set X)
    (op : IsOpen O) (sep : frontier s ∩ O ⊆ {p}) :
    ∃ t K : Set X, IsClosed K ∧ K ⊆ O ∧ Agree s t K ∧ (frontier t ∩ O).Subsingleton ∧
      ∀ x ∈ frontier t ∩ O, Bound x 2 := by
  exact PortCurve.move h p s O op sep

theorem tidy {X : Type} [MetricSpace X] (h : ∀ p : X, Bound p 3) (s F : Set X)
    (cl : IsClosed F) (away : Disjoint (frontier s) F) {b : ℕ} (bd : (frontier s).encard ≤ b) :
    ∃ t : Set X, (∀ x ∈ F, x ∈ s ↔ x ∈ t) ∧ Disjoint (frontier t) F ∧
      (frontier t).encard ≤ b ∧ ∀ x ∈ frontier t, Bound x 2 := by
  exact PortCurve.tidy h s F cl away bd

theorem ordinary (X : Type) [MetricSpace X] (h : ∀ p : X, Bound p 3) : Admits X 3 := by
  exact PortCurve.ordinary X h

theorem reaches {X : Type} [MetricSpace X] [ConnectedSpace X] (p : X) (A : Set X)
    (thin : (frontier A).Finite) (inCl : p ∈ closure A) (away : p ∉ A) :
    ∃ U ∈ 𝓝 p, ∀ W ∈ 𝓝 p, W ⊆ U → (frontier W ∩ A).Nonempty := by
  exact PortCurve.reaches p A thin inCl away

theorem directions {X : Type} [MetricSpace X] [ConnectedSpace X] (p : X)
    (A B C : Set X) (fa : (frontier A).Finite) (fb : (frontier B).Finite)
    (fc : (frontier C).Finite) (ab : Disjoint A B) (ac : Disjoint A C)
    (bc : Disjoint B C) (cl : p ∈ closure A ∩ closure B ∩ closure C)
    (out : p ∉ A ∪ B ∪ C) : ¬ Bound p 2 := by
  exact PortCurve.directions p A B C fa fb fc ab ac bc cl out

theorem collar {X : Type} [MetricSpace X] [ConnectedSpace X] (P C : Set X) (p : X)
    (regular : closure (interior C) = C) (cc : IsConnected C) (fin : (frontier C).Finite)
    (port : p ∈ frontier C) (fine : ∀ U ∈ 𝓝 p, ∃ W ∈ 𝓝 p, W ⊆ U ∧
      frontier W ⊆ P ∧ (frontier W).encard ≤ 2) (O : Set X) (o : O ∈ 𝓝 p) :
    ∃ q ∈ P, q ≠ p ∧ q ∈ interior C ∧ ∃ A B : Set X,
      IsClosed A ∧ IsClosed B ∧ IsConnected A ∧ IsConnected B ∧
      A ⊆ O ∧ A ∪ B = C ∧ A ∩ B = {q} ∧
      frontier A = {p,q} ∧ frontier B = (frontier C \ {p}) ∪ {q} := by
  exact PortCurve.collar P C p regular cc fin port fine O o

theorem posimodular {V E : Type} [Fintype E] (e : E → V × V) (S T : Set V) :
    width e (S \ T) + width e (T \ S) ≤ width e S + width e T := by
  exact PortCurve.posimodular e S T

theorem trim {V E ι : Type} [Fintype E] [Finite V] [Fintype ι] (e : E → V × V)
    (b : ℕ) (S : ι → Set V) (h : ∀ i, width e (S i) ≤ b) :
    ∃ T : ι → Set V, (⋃ i, T i) = (⋃ i, S i) ∧ (∀ i, T i ⊆ S i ∧ width e (T i) ≤ b) ∧
      ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
  exact PortCurve.trim e b S h

theorem pairing {A : Type} [TopologicalSpace A] [T2Space A] (D : Diagram A) :
    Equivalence (Related D.touch) ∧
      ∀ x y z, Related D.touch x y → Related D.touch x z → x = y ∨ x = z ∨ y = z := by
  exact PortCurve.pairing D

theorem host {A : Type} [TopologicalSpace A] [T2Space A] [CompactSpace A] [Nonempty A]
    (D : Diagram A) {b : ℕ} (hb : 2 ≤ b) (deg : Degrees D b) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (q : A → Y), CompactSpace Y ∧ ConnectedSpace Y ∧
      TopologicalSpace.MetrizableSpace Y ∧ Continuous q ∧ Surjective q ∧
      (∀ x y, q x = q y ↔ Related D.touch x y) ∧ Admits Y b := by
  exact PortCurve.host D hb deg

theorem embed {A X Y : Type} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] (D : Diagram A)
    (F : Drawing D X) (q : A → Y) (c : Continuous q)
    (rel : ∀ x y, q x = q y ↔ Related D.touch x y) :
    ∃ f : X → Y, IsEmbedding f ∧ ∀ x a, (∀ n, x ∈ F.piece n a) → f x = q a := by
  exact PortCurve.embed D F q c rel

theorem shrink_mesh {A X : Type} [TopologicalSpace A] [CompactSpace A] [TopologicalSpace X]
    [CompactSpace X] (D : Diagram A) (H : ℕ → A → Set X) (cl : ∀ n a, IsClosed (H n a))
    (fixed : ∀ n x y, y ∈ D.cell n x → H n y = H n x)
    (sub : ∀ n a, H (n+1) a ⊆ H n a) (single : ∀ a, (⋂ n, H n a).Subsingleton) :
    ∀ p, ∀ U ∈ 𝓝 p, ∃ m, ∀ n ≥ m, ∀ a, p ∈ H n a → H n a ⊆ U := by
  exact PortCurve.shrink_mesh D H cl fixed sub single

theorem inherited {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (e : IsEmbedding f) {b : ℕ} (h : Admits Y b) : Admits X b := by
  exact PortCurve.inherited f e h

end PortCurveChallenge
