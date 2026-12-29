module

public import LateClique.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN PROCESS DEFINITIONS
namespace LateClique

variable {V : Type}

abbrev Graph (V : Type) := V → V → Prop

def emptyGraph : Graph V := fun _ _ => False

/-- Addition of an undirected edge, presented by either ordered pair. -/
def link (G : Graph V) (x y : V) : Graph V := fun v w =>
  G v w ∨ (v = x ∧ w = y) ∨ (v = y ∧ w = x)

def Simple (G : Graph V) : Prop :=
  (∀ v, ¬ G v v) ∧ (∀ v w, G v w → G w v)

def separated (G : Graph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∉ S, ¬ G x y

/-- A nontrivial cut without an edge. -/
def disconnected (G : Graph V) : Prop :=
  ∃ S : Finset V, S.Nonempty ∧ (∃ v, v ∉ S) ∧ separated G S

variable [Fintype V]

def neighbors (G : Graph V) (v : V) := univ.filter (G v)

def deg (G : Graph V) (v : V) := #(neighbors G v)

def regular (d : ℕ) (G : Graph V) : Prop := ∀ v, deg G v = d

/-- The vertices of U that still have positive deficit. -/
def active (d : ℕ) (U : Finset V) (G : Graph V) := U.filter fun v => deg G v < d

/-- Every permissible undirected edge occurs in both orientations. -/
def options (d : ℕ) (U : Finset V) (G : Graph V) :=
  ((active d U G) ×ˢ (active d U G)).filter fun p => p.1 ≠ p.2 ∧ ¬ G p.1 p.2

/-- Expectation of a payoff after t steps of the random d-process.
A stopped graph stays fixed for all remaining steps. -/
def run (d : ℕ) (f : Graph V → ℝ) : ℕ → Graph V → ℝ
  | 0, G => f G
  | t+1, G =>
    if (options d univ G).Nonempty then
      (∑ p ∈ options d univ G, run d f t (link G p.1 p.2)) / #(options d univ G)
    else run d f t G

def indicator (E : Graph V → Prop) (G : Graph V) : ℝ := if E G then 1 else 0

/-- Terminal event probability. The horizon is the maximum possible number of edges. -/
def process (d : ℕ) (E : Graph V → Prop) : ℝ :=
  run d (indicator E) (d * Fintype.card V / 2) emptyGraph

def finish (n d : ℕ) : ℝ := process (V := Fin n) d (regular d)

def joint (n d : ℕ) : ℝ :=
  process (V := Fin n) d (fun G => regular d G ∧ disconnected G)

/-- Probability of a disconnected outcome given a regular finish, when finish is positive. -/
def conditional (n d : ℕ) : ℝ := joint n d / finish n d

/-- A simple partial graph confined to U with the required degree bound. -/
structure Valid (d : ℕ) (U : Finset V) (G : Graph V) : Prop where
  simple : Simple G
  inside : ∀ x y, G x y → x ∈ U
  bound : ∀ v, deg G v ≤ d

def deficit (d : ℕ) (U : Finset V) (G : Graph V) : ℕ :=
  ∑ v ∈ U, (d - deg G v)

/-- All vertices of U are saturated while all other vertices are untouched. -/
def prepared (d : ℕ) (U : Finset V) (G : Graph V) : Prop :=
  Valid d U G ∧ deficit d U G = 0

end LateClique
-- END PROCESS DEFINITIONS
