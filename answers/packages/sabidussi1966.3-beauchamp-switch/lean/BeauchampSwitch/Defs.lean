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
