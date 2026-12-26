module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open SimpleGraph

namespace BeauchampSwitch

variable {V : Type*}

def move (G : SimpleGraph V) (z w x : V) : SimpleGraph V :=
  (G \ edge z w) ⊔ edge z x

def Leaf (G : SimpleGraph V) (z w : V) : Prop :=
  G.Adj z w ∧ ∀ v, G.Adj z v → v = w

variable [Fintype V]

/-- Transmission and its reciprocal are computed exactly. -/
noncomputable def score (G : SimpleGraph V) (u : V) : ℚ := ∑ v, (G.dist u v : ℚ)

noncomputable def beta (G : SimpleGraph V) : ℚ := ∑ v, (score G v)⁻¹

def Median (G : SimpleGraph V) (x : V) : Prop := ∀ v, score G x ≤ score G v

noncomputable def valency (G : SimpleGraph V) (x : V) : ℚ := by
  classical
  exact ∑ v, if G.Adj x v then (1 : ℚ) else 0

end BeauchampSwitch
open BeauchampSwitch
namespace BeauchampSwitchChallenge

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x w z : V}

/-- Reattaching a leaf in any connected graph changes only distances involving it. -/
theorem leaf_formula (hc : G.Connected) (hz : Leaf G z w) (h : x ≠ z) :
    (move G z w x).Connected ∧ Leaf (move G z w x) z x ∧
    score (move G z w x) z = score G x + Fintype.card V - 2 - G.dist x w ∧
    ∀ v, v ≠ z →
      score (move G z w x) v = score G v + G.dist v x - G.dist v w := by sorry

/-- A local degree test when all the neighbors of w other than x are leaves. -/
theorem local_gain (hc : G.Connected) (hx : G.Adj x w) (hz : Leaf G z w) (ne : x ≠ z)
    (star : ∀ v, G.Adj w v → v ≠ x → Leaf G v w)
    (hs : score G x ≤ score G w)
    (hd : valency G w ≤ valency G x + (score G w - score G x) + 2) :
    beta G < beta (move G z w x) := by sorry

/-- Every admissible switch to a median succeeds through diameter three. -/
theorem short_gain (ht : G.IsTree) (diam : ∀ u v, G.dist u v ≤ 3) (hm : Median G x)
    (zw : G.Adj z w) (ne : x ≠ z) (fresh : ¬ G.Adj x z) (adm : G.dist x w ≤ G.dist x z) :
    beta G < beta (move G z w x) := by sorry

/-- A leaf switch to the unique median can decrease the index at diameter four. -/
theorem reversal (m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x w z : V),
      Fintype.card V = 8 * m + 41 ∧ G.IsTree ∧ (move G z w x).IsTree ∧
      (∀ u v, G.dist u v ≤ 4) ∧ (∃ u v, G.dist u v = 4) ∧
      (∀ u v, (move G z w x).dist u v ≤ 4) ∧ (∃ u v, (move G z w x).dist u v = 4) ∧
      Leaf G z w ∧ G.Adj x w ∧ x ≠ z ∧ ¬ G.Adj x z ∧ G.dist x w < G.dist x z ∧
      (∀ v, v ≠ x → score G x < score G v) ∧
      (∀ v, v ≠ x → score (move G z w x) x < score (move G z w x) v) ∧
      beta (move G z w x) < beta G := by sorry

/-- A tied median in an example of order 20. -/
theorem tied_example :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x w z : V),
      Fintype.card V = 20 ∧ G.IsTree ∧ (move G z w x).IsTree ∧ Leaf G z w ∧
      G.Adj x w ∧ x ≠ z ∧ ¬ G.Adj x z ∧ G.dist x w < G.dist x z ∧
      Median G x ∧ score G w = score G x ∧ beta (move G z w x) < beta G := by sorry

/-- A unique median in an example of order 27. -/
theorem unique_example :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (x w z : V),
      Fintype.card V = 27 ∧ G.IsTree ∧ (move G z w x).IsTree ∧ Leaf G z w ∧
      G.Adj x w ∧ x ≠ z ∧ ¬ G.Adj x z ∧ G.dist x w < G.dist x z ∧
      (∀ v, v ≠ x → score G x < score G v) ∧ beta (move G z w x) < beta G := by sorry

/-- Pairwise comparison of transmissions under a permutation of the vertices. -/
theorem pairing [Nontrivial V] {H : SimpleGraph V} (hn : H.Connected)
    (p : Equiv.Perm V)
    (small : ∀ v, min (score H v) (score H (p v)) ≤ min (score G v) (score G (p v)))
    (sums : ∀ v, score H v + score H (p v) ≤ score G v + score G (p v))
    (strict : ∃ v, score H v + score H (p v) < score G v + score G (p v)) :
    beta G < beta H := by sorry

end BeauchampSwitchChallenge
