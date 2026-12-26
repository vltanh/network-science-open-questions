module

public import FactorObstructions.Graph

@[expose] public section

open Finset
open scoped Classical

namespace FactorObstructions.Graph

variable {V E : Type*} [Fintype V] [Fintype E] {G : Graph V E} {x w : E → ℝ}
  {M : Finset E} {S : Finset V} {u v : V} {a b e : E}

/-- A spanning subgraph of degrees zero and two. Parallel pairs are allowed. -/
def Packing (G : Graph V E) (N : Finset E) : Prop :=
  ∀ v, (N ∩ G.star v).card = 0 ∨ (N ∩ G.star v).card = 2

noncomputable def blossom (G : Graph V E) (x : E → ℝ) (S : Finset V) (A : Finset E) : ℝ :=
  ∑ e ∈ G.cut S, if e ∈ A then 1 - x e else x e

/-- Full packing constraints, including blossoms across every cut. -/
structure Feasible (G : Graph V E) (x : E → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ x e
  bound : ∀ e, x e ≤ 1
  degree : ∀ v, ∑ e ∈ G.star v, x e ≤ 2
  valid : ∀ S A, A ⊆ G.cut S → Odd A.card → 1 ≤ G.blossom x S A

def Bridgeless (G : Graph V E) : Prop := ∀ S, (G.cut S).card ≠ 1

def DegreeCap (G : Graph V E) (d : ℝ) : Prop := ∀ v, ((G.star v).card : ℝ) ≤ d

/-- Only cuts of fewer than h edges need to be tested. B is the box bound. -/
structure Relax (G : Graph V E) (B : ℝ) (h : ℕ) (y : E → ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ y e
  bound : ∀ e, y e ≤ B
  degree : ∀ v, ∑ e ∈ G.star v, y e ≤ 2
  valid : ∀ S, (G.cut S).card < h → ∀ A, A ⊆ G.cut S → Odd A.card → 1 ≤ G.blossom y S A

end FactorObstructions.Graph
