module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open SimpleGraph

namespace MedianStability
variable {V : Type*}

/-- Move the edge from w to x, keeping its endpoint z. -/
def switch (G : SimpleGraph V) (x z w : V) : SimpleGraph V :=
  (G \ edge z w) ⊔ edge x z

/-- New edges touch x, and no distance from x increases. -/
def Improves (G H : SimpleGraph V) (x : V) : Prop :=
  H.Connected ∧ (∀ u v, H.Adj u v → G.Adj u v ∨ u = x ∨ v = x) ∧
    ∀ v, H.dist x v ≤ G.dist x v

variable [Fintype V]

/-- Sum of graph distances, with values in the integers for taking differences. -/
noncomputable def total (G : SimpleGraph V) (x : V) : ℤ :=
  ∑ v, (G.dist x v : ℤ)

/-- Sabidussi's center is the set of minimizers of the distance sum. -/
def Median (G : SimpleGraph V) (x : V) : Prop :=
  ∀ y, total G x ≤ total G y

/-- Each voter contributes its distance advantage for x over y, capped in both directions. -/
noncomputable def margin (G : SimpleGraph V) (x y : V) (r : ℕ) : ℤ :=
  ∑ v, max (-(r : ℤ)) (min (r : ℤ) ((G.dist y v : ℤ) - G.dist x v))

/-- No competitor beats x in a vote by distance. Ties abstain. -/
def Unbeaten (G : SimpleGraph V) (x : V) : Prop :=
  ∀ y, 0 ≤ ∑ v, (if G.dist x v < G.dist y v then (1 : ℤ)
    else if G.dist y v < G.dist x v then -1 else 0)

end MedianStability
