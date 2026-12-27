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

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace StrictExchange

section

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
    When g is positive each improvement is represented once up to label permutations. -/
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

end

section

/-- A group has a horizontal and a vertical vertex at each grid point. -/
abbrev Slot (P : Type) := Option P × Fin 10
abbrev Site (P : Type) := Slot P × Slot P × Bool
abbrev Fiber (X P : Type) := X × Site P

def factor (P : Type) [Fintype P] : ℕ := Fintype.card (Site P)

variable {X P B : Type}

def whole (P : Type) (x : X → B) : Fiber X P → B := x ∘ Prod.fst

def Mixed (y : Fiber X P → B) : Prop := ∃ u s t, y (u,s) ≠ y (u,t)

def Supported (y : Fiber X P → B) (z : X → B) : Prop :=
  ∀ u, ∃ s, y (u,s) = z u

def CutMatching (G : SimpleGraph X) (x : X → B) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → x u ≠ x v → x u ≠ x w → v = w

variable [Fintype X]

/-- Every vertex has degree three, and adjacent vertices have opposite colors. -/
def CubicBipartite (G : SimpleGraph X) : Prop :=
  (∀ u, #(univ.filter (G.Adj u)) = 3) ∧ ∃ χ : X → Bool, ∀ u v, G.Adj u v → χ u ≠ χ v

variable [Fintype P]

/-- Directed contacts have one source and one destination at each port.
    Parallel contacts and contacts within a group are allowed. -/
def wireCost (π : Equiv.Perm (X × P)) (z : X → B) : ℤ :=
  ∑ a, bit (z a.1 ≠ z (π a).1)

/-- Exact balanced simulation by a simple cubic bipartite graph.
    Every split assignment admits a whole rounding saving two or
    more undirected edges without introducing an absent label. -/
structure Simulation (π : Equiv.Perm (X × P)) (L : SimpleGraph (Fiber X P)) : Prop where
  cubic : CubicBipartite L
  groups : Joined L Prod.fst
  contacts : ∀ a, ∃ i j, L.Adj (a.1,i) ((π a).1,j)
  matching : ∀ {B : Type} (z : X → B), CutMatching L (whole P z)
  exact_cost : ∀ {B : Type} (z : X → B), cost L (whole P z) = 2 * wireCost π z
  round : ∀ {B : Type} [Fintype B] {n : ℕ} (y : Fiber X P → B),
    Balanced y (n * factor P) → Mixed y →
    ∃ z, Balanced z n ∧ Supported y z ∧ 2 * wireCost π z + 4 ≤ cost L y

/-- Use an extra port at each base vertex for a permutation of the base. -/
abbrev LargeBoard (V : Type) [Fintype V] (k : ℕ) :=
  Fiber (Board V k) (Option (Board V k))

end

section

variable {U I : Type} {w : ℕ}

/-- An ordered clause specifies the variable and satisfying value at each position. -/
abbrev Formula (U I : Type) (w : ℕ) := I → Fin w → U × Bool

def TrueAt (φ : Formula U I w) (x : U → Bool) (i : I) (j : Fin w) : Prop :=
  x (φ i j).1 = (φ i j).2

def First (φ : Formula U I w) (x : U → Bool) (i : I) (j : Fin w) : Prop :=
  TrueAt φ x i j ∧ ∀ t, t < j → ¬TrueAt φ x i t

/-- Two positions can occur together as first true literals. -/
def agreement (φ : Formula U I w) : SimpleGraph (I × Fin w) where
  Adj a b := a.1 ≠ b.1 ∧ ∃ x, First φ x a.1 a.2 ∧ First φ x b.1 b.2
  symm := ⟨by rintro a b ⟨e,x,s,t⟩; exact ⟨e.symm,x,t,s⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def positions [Fintype I] (φ : Formula U I w) (x : U → Bool) : Finset (I × Fin w) :=
  univ.filter fun a => First φ x a.1 a.2

end

end StrictExchange
-- END SHARED DEFINITIONS

end
