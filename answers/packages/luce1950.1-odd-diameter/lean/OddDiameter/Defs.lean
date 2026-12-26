module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
open scoped Classical

namespace OddDiameter

variable {V : Type*}

inductive Walk (G : V → Finset V) : V → V → ℕ → Prop
  | stop (v : V) : Walk G v v 0
  | step {a b c : V} {t : ℕ} (e : b ∈ G a) (w : Walk G b c t) : Walk G a c (t+1)

/-- A nonempty walk is required even for a vertex returning to itself. -/
def Within (G : V → Finset V) (n : ℕ) : Prop :=
  ∀ a b, ∃ t, 0 < t ∧ t ≤ n ∧ Walk G a b t

/-- Ordinary diameter permits the empty walk from a vertex to itself. -/
def Ordinary (G : V → Finset V) (n : ℕ) : Prop :=
  ∀ a b, ∃ t, t ≤ n ∧ Walk G a b t

/-- Each step of a run leaves a vertex of outdegree one. -/
inductive Run (G : V → Finset V) : V → V → ℕ → Prop
  | stop (v : V) : Run G v v 0
  | step {a b c : V} {t : ℕ} (e : G a = {b}) (r : Run G b c t) : Run G a c (t+1)

def HasRun (G : V → Finset V) (k : ℕ) : Prop := ∃ a b, Run G a b k

def Branch (G : V → Finset V) (v : V) : Prop := 2 ≤ (G v).card

def Full (G : V → Finset V) (k : ℕ) (v : V) : Prop :=
  Branch G v ∧ ∀ w ∈ G v, ∃ u, Run G w u k

/-- Ordinary distances rooted at a vertex with a chosen shortest-path tree. -/
structure Search (G : V → Finset V) (x : V) (n : ℕ) where
  level : V → ℕ
  parent : V → V
  start : level x = 0
  bound : ∀ v, level v ≤ n
  best : ∀ v t, Walk G x v t → level v ≤ t
  found : ∀ v, Walk G x v (level v)
  earlier : ∀ v, v ≠ x → level (parent v) + 1 = level v
  link : ∀ v, v ≠ x → v ∈ G (parent v)

def load (G : V → Finset V) (v : V) : ℕ := (G v).card - 1

variable [Fintype V]

/-- An ordinary budget is used below the order minus one. -/
def Budget (G : V → Finset V) (n : ℕ) : Prop :=
  Within G n ∨ (n+1 < Fintype.card V ∧ Ordinary G n)

noncomputable def rev (G : V → Finset V) (v : V) : Finset V := univ.filter fun u => v ∈ G u

def size (G : V → Finset V) : ℕ := ∑ v, (G v).card

def excess (G : V → Finset V) : ℕ := ∑ v, load G v

variable {G : V → Finset V} {x : V} {n : ℕ}

noncomputable def Search.children (T : Search G x n) (v : V) : Finset V :=
  univ.filter fun w => w ≠ x ∧ T.parent w = v

noncomputable def Search.unused (T : Search G x n) (v : V) : ℕ :=
  (G v \ T.children v).card

/-- The distance and non-tree charges at v for a budget of 2k+1. -/
noncomputable def Search.charge (T : Search G x n) (k : ℕ) (v : V) : ℕ :=
  (T.level v - (k+1)) * load G v + (n - T.level v) * T.unused v

end OddDiameter
