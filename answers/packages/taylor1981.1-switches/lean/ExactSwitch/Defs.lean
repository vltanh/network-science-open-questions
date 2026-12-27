module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Logic.Relation

@[expose] public section
open Finset

namespace ExactSwitch

/-- The diagonal records twice the loop multiplicity. -/
abbrev Graph (V : Type) := V → V → ℕ

variable {V : Type}

/-- The flag selects pseudographs when true and loopless multigraphs otherwise. -/
structure Valid (l : Bool) (G : Graph V) : Prop where
  symm : ∀ i j, G i j = G j i
  diag : ∀ i, if l then Even (G i i) else G i i = 0

def relabel (G : Graph V) (p : Equiv.Perm V) : Graph V := fun i j ↦ G (p i) (p j)

def degree [Fintype V] (G : Graph V) (i : V) : ℕ := ∑ j, G i j

/-- Two nonempty shores of the remaining graph with no crossing edge. -/
structure Shores (G : Graph V) (A B : Finset V) : Prop where
  left : A.Nonempty
  right : B.Nonempty
  disj : Disjoint A B
  sep : ∀ x ∈ A, ∀ y ∈ B, G x y = 0

/-- Minimum size of the complement of a pair of shores. -/
def Exact [Fintype V] (G : Graph V) (k : ℕ) : Prop :=
  (∃ A B, Shores G A B ∧ #A + #B + k = Fintype.card V) ∧
    ∀ A B, Shores G A B → #A + #B + k ≤ Fintype.card V

def Missing (G : Graph V) : Prop := ∃ i j, i ≠ j ∧ G i j = 0

def MatchingZeros (G : Graph V) : Prop :=
  ∀ i j t, i ≠ j → i ≠ t → G i j = 0 → G i t = 0 → j = t

def Four (a b c d : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

variable [DecidableEq V]

/-- The incidence matrix contribution of one undirected edge, possibly a loop. -/
def edge (a b : V) : Graph V := fun i j ↦
  (if i = a ∧ j = b then 1 else 0) + (if i = b ∧ j = a then 1 else 0)

/-- Delete ab and cd and insert ac and bd, requiring both copies to be available. -/
def Switch (l : Bool) (G H : Graph V) : Prop :=
  ∃ a b c d, (l = true ∨ Four a b c d) ∧ ∀ i j,
    edge a b i j + edge c d i j ≤ G i j ∧
    H i j + edge a b i j + edge c d i j = G i j + edge a c i j + edge b d i j

variable [Fintype V]

def Step (l : Bool) (k : ℕ) (G H : Graph V) : Prop :=
  Valid l G ∧ Exact G k ∧ Valid l H ∧ Exact H k ∧ Switch l G H

def Walk (l : Bool) (k : ℕ) : Graph V → Graph V → Prop :=
  Relation.ReflTransGen (Step l k)

/-- The first realization is isolated and no labelling of the second is reachable. -/
structure Obstruction (l : Bool) (G H : Graph V) : Prop where
  first : Valid l G
  second : Valid l H
  common : degree G = degree H
  exactFirst : Exact G 1
  exactSecond : Exact H 1
  isolated : ∀ J, Step l 1 G J → J = G
  separated : ∀ p, ¬ Walk l 1 G (relabel H p)

def pendant (a b t : ℕ) : Graph (Fin 4) :=
  ![![0, a, b, t], ![a, 0, t, 0], ![b, t, 0, 0], ![t, 0, 0, 0]]

def chain (a b t : ℕ) : Graph (Fin 4) :=
  ![![0, a, b + t, 0], ![a, 0, 0, t], ![b + t, 0, 0, 0], ![0, t, 0, 0]]

def endLoops (p : ℕ) : Graph (Fin 3) :=
  ![![2 * p, 2, 0], ![2, 0, 2], ![0, 2, 0]]

def splitLoops (p : ℕ) : Graph (Fin 3) :=
  ![![2 * (p - 1), 2, 2], ![2, 2, 0], ![2, 0, 0]]

end ExactSwitch
