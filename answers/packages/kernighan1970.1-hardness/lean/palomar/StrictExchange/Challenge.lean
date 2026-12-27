module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Strict local optimality in balanced graph partitioning

Vertices have unit size and a label assignment has equal fibers.
The cost counts both orientations of each external edge. For every
simple graph on N vertices and 3 ≤ h ≤ N, there is an encoding on
16 k N vertices whose improving partitions up to relabeling are
in bijection with the h-cliques. The incumbent is strictly optimal
on every proper subcollection. Each improvement gains two ordered
units and has a unique nearest labeling with h departures per block.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace StrictExchange

variable {V X B : Type}

/-- Integer indicator of a proposition. -/
def bit (P : Prop) : ℤ := if P then 1 else 0

/-- The vertex sets representing cliques of the specified order. -/
def Witness (H : SimpleGraph V) (h : ℕ) (S : Finset V) : Prop :=
  #S = h ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → H.Adj u v

/-- Relabeling preserves the underlying partition. -/
def Same (x y : X → B) : Prop := ∃ σ : Equiv.Perm B, y = σ ∘ x

/-- A universal vertex in each induced block. -/
def Hubs (G : SimpleGraph X) (x : X → B) : Prop :=
  ∀ i, ∃ u, x u = i ∧ ∀ v, x v = i → v ≠ u → G.Adj u v

/-- Each label induces a connected graph. -/
def Joined (G : SimpleGraph X) (x : X → B) : Prop :=
  ∀ i, (G.induce {u | x u = i}).Connected

variable [Fintype X]

def load (x : X → B) (i : B) : ℤ := ∑ u, bit (x u = i)

/-- Every label occurs exactly n times. -/
def Balanced (x : X → B) (n : ℕ) : Prop := ∀ i, load x i = n

/-- Count both directions of an undirected cut. -/
def cost (G : SimpleGraph X) (x : X → B) : ℤ :=
  ∑ u, ∑ v, bit (G.Adj u v) * bit (x u ≠ x v)

/-- Hamming distance of labeled assignments. -/
def distance (x y : X → B) : ℤ := ∑ u, bit (x u ≠ y u)

/-- Members of old block i outside new block j. -/
def lost (x y : X → B) (i j : B) : ℤ :=
  ∑ u, bit (x u = i) * bit (y u ≠ j)

/-- A genuinely different partition retaining any old block must cost more. -/
def Strict (G : SimpleGraph X) (x : X → B) (n : ℕ) : Prop :=
  ∀ y, Balanced y n → (∃ i j, ∀ u, x u = i → y u = j) →
    ¬ Same x y → cost G x < cost G y

/-- A map from h-cliques to partitions with prescribed
    block size n, departures per block r and ordered gain g.
    An improvement is represented once up to label permutations. -/
structure Encoding (H : SimpleGraph V) (h n r : ℕ) (g : ℤ)
    (G : SimpleGraph X) (x : X → B) (route : Finset V → X → B) : Prop where
  initial : Balanced x n
  strict : Strict G x n
  tie : ∀ y, Balanced y n → cost G y = cost G x → Same x y
  realizes : ∀ S, Witness H h S → Balanced (route S) n ∧ cost G x - cost G (route S) = g
  unique : ∀ S T, Witness H h S → Witness H h T → Same (route S) (route T) → S = T
  complete : ∀ y, Balanced y n → cost G y < cost G x → ∃ S, Witness H h S ∧ Same (route S) y
  movement : ∀ S, Witness H h S → ∀ i, lost x (route S) i i = r
  nearest : ∀ S, Witness H h S → ∀ y, Same (route S) y →
    distance x (route S) ≤ distance x y ∧
    (distance x (route S) = distance x y → y = route S)

/-- Movers and anchors, each indexed by its original label. -/
abbrev Board (V : Type) [Fintype V] (k : ℕ) :=
  (Fin k × V) ⊕ (Fin k × Fin (15 * Fintype.card V))

end StrictExchange
-- END SHARED DEFINITIONS

end

open StrictExchange

namespace StrictExchangeChallenge

variable {V X B : Type}

theorem encode [Fintype V] (H : SimpleGraph V) {k h : ℕ} (hk : 2 ≤ k) (hh : 3 ≤ h)
    (le : h ≤ Fintype.card V) :
    ∃ (G : SimpleGraph (Board V k)) (x : Board V k → Fin k) (route : Finset V → Board V k → Fin k),
      G.Connected ∧ Hubs G x ∧ (∀ S, Witness H h S → Hubs G (route S)) ∧
      Encoding H h (16 * Fintype.card V) h 2 G x route := by sorry

theorem profile [Fintype X] [Fintype B]
    {H : SimpleGraph V} {h n r : ℕ} {g : ℤ} {G : SimpleGraph X} {x : X → B}
    {route : Finset V → X → B} (code : Encoding H h n r g G x route)
    {S : Finset V} (wit : Witness H h S) :
    distance x (route S) = (Fintype.card B : ℤ) * r := by sorry

end StrictExchangeChallenge
