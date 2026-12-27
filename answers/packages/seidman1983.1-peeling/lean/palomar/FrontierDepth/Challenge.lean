module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Order.Lattice.Nat

/-!
# Sharp peeling bounds from frontier patterns

The graph frontier lies outside the target core. The optional starting-core
condition specifies the restricted version of the path question.
A vertex function gives lower bounds on the number of target-core neighbors.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FrontierDepth

variable {A V : Type}

/-- Number of neighbors of x in S. -/
def count (H : SimpleGraph A) (S : Finset A) (x : A) : ℕ := #(S.filter (H.Adj x))

/-- The constant contribution s x counts guaranteed neighbors in the target core. -/
def Pass (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (S : Finset A) : Prop :=
  ∀ x ∈ S, k ≤ s x + count H S x

def step (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (S : Finset A) : Finset A :=
  S.filter (fun x ↦ k ≤ s x + count H S x)

def peel (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (S : Finset A) : ℕ → Finset A
  | 0 => S
  | r + 1 => step H s k (peel H s k S r)

variable [Fintype A] [Fintype V]

/-- Union of all vertex sets meeting the threshold. -/
def weighted (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) : Finset A :=
  univ.filter fun x ↦ ∃ S, x ∈ S ∧ Pass H s k S

def core (G : SimpleGraph V) (k : ℕ) : Finset V := weighted G 0 k

/-- The frontier is taken in the original graph. -/
def frontier (G : SimpleGraph V) (k : ℕ) : Finset V :=
  univ.filter fun x ↦ x ∉ core G k ∧ 0 < count G (core G k) x

/-- The flag requires every pattern vertex to belong to the starting core. -/
def start (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (b : Bool) : Finset A :=
  if b then univ else weighted H s (k - 1)

def survivors (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (b : Bool) :=
  peel H s k (start H s k b)

/-- Least number of simultaneous deletion rounds to reach the target. -/
def duration (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (b : Bool) : ℕ :=
  sInf {r | survivors H s k b r = weighted H s k}

/-- The transition from the (k-1)-core to the k-core, Seidman's i_(k-1) for k ≥ 1. -/
def rounds (G : SimpleGraph V) (k : ℕ) : ℕ := duration G 0 k false

/-- The host may have extra edges among the displayed vertices. -/
structure Occurs (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (b : Bool)
    (G : SimpleGraph V) (f : A → V) : Prop where
  inj : Function.Injective f
  edges : ∀ x y, H.Adj x y → G.Adj (f x) (f y)
  front : ∀ x, f x ∈ frontier G k
  support : ∀ x, s x ≤ count G (core G k) (f x)
  shell : b = true → ∀ x, f x ∈ core G (k - 1)

/-- A universal lower bound attained with a clique core and exactly H as the induced frontier. -/
def Sharp (H : SimpleGraph A) (s : A → ℕ) (k : ℕ) (b : Bool) (d : ℕ) : Prop :=
  (∀ {U : Type} [Fintype U] (G : SimpleGraph U) (f : A → U),
    Occurs H s k b G f → d ≤ rounds G k) ∧
  ∃ G : SimpleGraph (Fin (k + 1) ⊕ A), Occurs H s k b G Sum.inr ∧
    (∀ i, Sum.inl i ∈ core G k) ∧
    (∀ i j, i ≠ j → G.Adj (Sum.inl i) (Sum.inl j)) ∧
    (∀ x y, G.Adj (Sum.inr x) (Sum.inr y) ↔ H.Adj x y) ∧ rounds G k = d

/-- A t-edge path has t + 1 vertices. -/
abbrev line (t : ℕ) := SimpleGraph.pathGraph (t + 1)

def pathValue (k q t : ℕ) (b : Bool) : ℕ :=
  if q + 1 = k then 1
  else if q + 2 = k ∧ 0 < t then t / 2 + 1
  else if b then 1 else 0

end FrontierDepth

open FrontierDepth

namespace FrontierDepthChallenge

theorem comparison {A V : Type} [Fintype A] [Fintype V] {H : SimpleGraph A} {s : A → ℕ}
    {k : ℕ} {b : Bool} {G : SimpleGraph V} {f : A → V} (h : Occurs H s k b G f) :
    weighted H s k = ∅ ∧
    (∀ r x, x ∈ survivors H s k b r → f x ∈ survivors G 0 k false r) ∧
    duration H s k b ≤ rounds G k := by sorry

theorem optimum {A : Type} [Fintype A] (H : SimpleGraph A) (s : A → ℕ) (k : ℕ)
    (b : Bool) (hs : ∀ x, 0 < s x) (w : weighted H s k = ∅) :
    Sharp H s k b (duration H s k b) := by sorry

theorem pathImpossible {V : Type} [Fintype V] (k q t : ℕ) (b : Bool)
    (G : SimpleGraph V) (f : Fin (t + 1) → V)
    (h : k ≤ q ∨ (0 < t ∧ k ≤ q + 1)) : ¬ Occurs (line t) (fun _ ↦ q) k b G f := by sorry

theorem pathOptimum (k q t : ℕ) (b : Bool) (hq : 0 < q)
    (feasible : q < k) (long : 0 < t → q + 1 < k) :
    Sharp (line t) (fun _ ↦ q) k b (pathValue k q t b) := by sorry

theorem higher (k t : ℕ) (b : Bool) (hk : 4 ≤ k) :
    Sharp (line t) (fun _ ↦ 1) k b (if b then 1 else 0) := by sorry

theorem supported (k t : ℕ) (b : Bool) (hk : 3 ≤ k) (ht : 0 < t) :
    Sharp (line t) (fun _ ↦ k - 2) k b (t / 2 + 1) := by sorry

end FrontierDepthChallenge
