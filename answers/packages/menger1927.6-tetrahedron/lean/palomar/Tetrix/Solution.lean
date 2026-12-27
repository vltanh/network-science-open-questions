module

public import Tetrix.Grid

public section
open Set Function Topology
open Tetrix
open scoped Classical

namespace TetrixChallenge

theorem construction (k : ℕ) :
    stage 0 = {x : Point | (∑ i, x i) = 1 ∧ ∀ i, 0 ≤ x i} ∧
      stage (k+1) = ⋃ i, corner i '' stage k := by
  exact Tetrix.construction k

theorem locate (k : ℕ) (u : Address) {x y : Point}
    (a : x ∈ cell k u) (b : y ∈ cell k u) : dist x y ≤ radius k := by
  exact Tetrix.locate k u a b

theorem coding (u : Address) : ∃! x : Point, ∀ k, x ∈ cell k u := by
  exact Tetrix.coding u

theorem coherent (x : Point) :
    x ∈ tetrahedron ↔ ∃ u : Address, ∀ k, x ∈ cell k u := by
  exact Tetrix.coherent x

theorem compare (k : ℕ) {u v : Address} {x y : Point}
    (a : x ∈ cell k u) (b : y ∈ cell k v) :
    (dist x y ≤ radius k → Near k u v) ∧ (Near k u v → dist x y ≤ 3 * radius k) := by
  exact Tetrix.compare k a b

theorem finitePrefix {X : Type} [MetricSpace X] (r : ℕ → ℕ) (k : ℕ) (x y : X)
    {u v s t : Address} (a : ∀ j < max k (r k), u j = s j)
    (b : ∀ j < max k (r k), v j = t j) : Fits r k x y u v ↔ Fits r k x y s t := by
  exact Tetrix.finitePrefix r k x y a b

theorem compactColoring {X : Type} [MetricSpace X] (h : Tests X) :
    ∃ (r : ℕ → ℕ) (c : X → Address), ∀ x y k, Fits r k x y (c x) (c y) := by
  exact Tetrix.compactColoring h

theorem criterion (X : Type) [MetricSpace X] [CompactSpace X] :
    Embeds X ↔ Tests X := by
  exact Tetrix.criterion X

theorem overlap {k : ℕ} {u v : Address} {x : Point} (a : x ∈ cell k u)
    (b : x ∈ cell k v) (ne : cell k u ≠ cell k v) :
    ∃ i : Letter, ∀ j, x j = offset k u j + if i = j then radius k else 0 := by
  exact Tetrix.overlap a b ne

theorem grid {n : ℕ} (R C : Fin n → Set Point)
    (rows : ∀ i, IsCompact (R i) ∧ IsConnected (R i) ∧ R i ⊆ tetrahedron)
    (cols : ∀ i, IsCompact (C i) ∧ IsConnected (C i) ∧ C i ⊆ tetrahedron)
    (rd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (cd : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hit : ∀ i j, (R i ∩ C j).Nonempty) : n ≤ 10 := by
  exact Tetrix.grid R C rows cols rd cd hit

end TetrixChallenge
