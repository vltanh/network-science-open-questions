module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.Ring.Parity

/-!
# Connectivity of uniform labelled pseudographs

Thresholds for vertex cuts and cycle-separating cuts in a prescribed degree sequence.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PseudoCuts

variable {V : Type}

/-- Counts on ordered pairs. The diagonal is twice the loop multiplicity. -/
abbrev Graph (V : Type) := V → V → ℕ

def Valid (G : Graph V) : Prop :=
  (∀ i j, G i j = G j i) ∧ ∀ i, Even (G i i)

variable [Fintype V]

def degree (G : Graph V) (i : V) : ℕ := ∑ j, G i j

/-- Each symmetric matrix of the prescribed degrees occurs once. -/
def graphs (d : V → ℕ) : Finset (Graph V) :=
  (univ.image fun G : (i : V) → V → Fin (d i + 1) ↦
    (fun i j ↦ (G i j).val : Graph V)).filter fun G ↦ Valid G ∧ degree G = d

def Simple (G : Graph V) : Prop :=
  (∀ i, G i i = 0) ∧ ∀ i j, G i j ≤ 1

def boundary (G : Graph V) (U : Finset V) : Finset V :=
  Uᶜ.filter fun j ↦ ∃ i ∈ U, 0 < G i j

def crossing (G : Graph V) (U : Finset V) : ℕ :=
  ∑ i ∈ U, ∑ j ∈ Uᶜ, G i j

def internal (G : Graph V) (U : Finset V) : ℕ :=
  ∑ i ∈ U, ∑ j ∈ U, G i j

/-- The set contains a nonempty subgraph with at least as many edges as vertices. -/
def Cyclic (G : Graph V) (U : Finset V) : Prop :=
  ∃ A ⊆ U, A.Nonempty ∧ 2 * #A ≤ internal G A

def Girth (G : Graph V) (g : ℕ) : Prop :=
  ∀ A : Finset V, A.Nonempty → 2 * #A ≤ internal G A → g ≤ #A

/-- Every cycle has total degree excess at least k. -/
def Cost (G : Graph V) (k : ℕ) : Prop :=
  ∀ A : Finset V, A.Nonempty → 2 * #A ≤ internal G A →
    2 * #A + k ≤ ∑ i ∈ A, degree G i

def Vertex (G : Graph V) (q : ℕ) : Prop :=
  ∀ U : Finset V, U.Nonempty → 2 * #U ≤ Fintype.card V → q ≤ #(boundary G U)

def CyclicEdge (G : Graph V) (k : ℕ) : Prop :=
  ∀ U : Finset V, 2 * #U ≤ Fintype.card V →
    Cyclic G U → Cyclic G Uᶜ → k ≤ crossing G U

def CyclicVertex (G : Graph V) (k : ℕ) : Prop :=
  ∀ U : Finset V, 2 * #U ≤ Fintype.card V →
    Cyclic G U → Cyclic G (U ∪ boundary G U)ᶜ → k ≤ #(boundary G U)

/-- Local obstructions determine all vertex thresholds and both cyclic thresholds at k. -/
def Predicts (G : Graph V) (k : ℕ) : Prop :=
  (∀ q, Vertex G q ↔ ∀ i, q ≤ #(boundary G {i})) ∧
  (CyclicEdge G k ↔ Cost G k) ∧ (CyclicVertex G k ↔ Cost G k)

end PseudoCuts

open PseudoCuts

namespace PseudoCutsChallenge

theorem switch {V : Type} [Fintype V] {d : V → ℕ} {R : ℕ}
    (hd : ∀ i, d i ≤ R) (u v : V) :
    (∑ i, d i) * #((graphs d).filter fun G ↦ 0 < G u v) ≤ (R ^ 3 + 2) * #(graphs d) := by sorry

theorem envelope (R : ℕ) :
    ∃ B : ℕ, ∀ {V : Type} [Fintype V] (d : V → ℕ), (∀ i, d i ≤ R) →
      Even (∑ i, d i) →
      let N := ∑ i, d i
      let A := #(graphs d) * ∏ i, (d i).factorial
      N.factorial ≤ (N + 1) * A ^ 2 ∧ A ^ 2 ≤ (N + 1) ^ B * N.factorial := by sorry

theorem transfer (R k : ℕ) :
    ∃ C N : ℕ, ∀ {V : Type} [Fintype V] (d : V → ℕ), (∀ i, 3 ≤ d i ∧ d i ≤ R) →
      N ≤ Fintype.card V →
      Fintype.card V * #((graphs d).filter fun G ↦ ¬Predicts G k) ≤ C * #(graphs d) := by sorry

theorem regular (r k : ℕ) (hr : 3 ≤ r) :
    ∃ C N : ℕ, ∀ (n : ℕ), N ≤ n →
      let F := graphs (fun _ : Fin n ↦ r)
      n * #(F.filter fun G ↦ ¬((Vertex G r ↔ Simple G) ∧
        (CyclicEdge G k ↔ Girth G ((k + (r - 2) - 1) / (r - 2))) ∧
        (CyclicVertex G k ↔ Girth G ((k + (r - 2) - 1) / (r - 2))))) ≤ C * #F := by sorry

theorem lowThreshold (R : ℕ) :
    ∃ C N : ℕ, ∀ {V : Type} [Fintype V] (d : V → ℕ) (r : ℕ), 3 ≤ r →
      (∀ i, r ≤ d i ∧ d i ≤ R) → N ≤ Fintype.card V →
      let L := #(univ.filter fun i ↦ d i ≤ r + 1)
      let B := #((graphs d).filter fun G ↦ ¬Vertex G r)
      L * #(graphs d) ≤ (R + 1) * Fintype.card V * B ∧
      Fintype.card V * B ≤ C * (1 + L) * #(graphs d) := by sorry

end PseudoCutsChallenge
