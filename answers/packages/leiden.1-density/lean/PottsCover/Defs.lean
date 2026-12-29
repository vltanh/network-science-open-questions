module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace PottsCover

variable {V : Type}

/-- Ordered edge indicator. -/
def edge (G : SimpleGraph V) (u v : V) : ℝ := if G.Adj u v then 1 else 0

/-- Neighbors of a vertex in a set. -/
def deg (G : SimpleGraph V) (C : Finset V) (u : V) := ∑ v ∈ C, edge G u v

/-- Directed incidence sum. On the diagonal it counts internal edges twice. -/
def arcs (G : SimpleGraph V) (S D : Finset V) := ∑ u ∈ S, deg G D u

def slack (G : SimpleGraph V) (g : ℝ) (C : Finset V) (v : V) :=
  deg G C v - g * (C.card - (1 : ℝ))

def score (G : SimpleGraph V) (g : ℝ) (C : Finset V) :=
  arcs G C C / 2 - g * C.card * (C.card - (1 : ℝ)) / 2

def quality (G : SimpleGraph V) (g : ℝ) (P : Finset (Finset V)) :=
  ∑ C ∈ P, score G g C

def IsPartition (P : Finset (Finset V)) : Prop :=
  (∀ v, ∃! C, C ∈ P ∧ v ∈ C) ∧ ∀ C ∈ P, C.Nonempty

/-- Offer to a set of vertices from a destination disjoint from it. -/
def offer (G : SimpleGraph V) (g : ℝ) (S D : Finset V) :=
  arcs G S D - g * S.card * D.card

def Dense (G : SimpleGraph V) (g : ℝ) (C : Finset V) : Prop :=
  ∀ S ⊆ C, 0 ≤ offer G g S (C \ S)

def NodeOptimal (G : SimpleGraph V) (g : ℝ) (P : Finset (Finset V)) : Prop :=
  ∀ C ∈ P, ∀ D ∈ insert ∅ P, D ≠ C → ∀ v ∈ C,
    offer G g {v} D ≤ slack G g C v

def SubsetOptimal (G : SimpleGraph V) (g : ℝ) (P : Finset (Finset V)) : Prop :=
  ∀ C ∈ P, ∀ D ∈ insert ∅ P, D ≠ C → ∀ S ⊆ C,
    offer G g S D ≤ offer G g S (C \ S)

def low (G : SimpleGraph V) (g : ℝ) (C : Finset V) :=
  C.filter (fun v => slack G g C v < 1-g)

def price (G : SimpleGraph V) (g : ℝ) (C : Finset V) (v : V) : ℝ :=
  if 2 ≤ C.card then (if v ∈ low G g C then 1/2 else 1) else 0

def Covers (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  (∀ v, 0 ≤ x v ∧ x v ≤ 1) ∧ ∀ u v, G.Adj u v → 1 ≤ x u + x v

def CostBound [Fintype V] (G : SimpleGraph V) (g : ℝ) (P : Finset (Finset V)) :=
  ∃ x : V → ℝ, Covers G x ∧ (1-g) * (∑ v, x v) ≤ 2 * quality G g P

def path : SimpleGraph (Fin 4) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun u h => h.elim (Nat.succ_ne_self u.val) (Nat.succ_ne_self u.val)⟩

def pathParts : Finset (Finset (Fin 4)) := {{1,2}, {0}, {3}}

abbrev StarVertex (n : ℕ) := Bool ⊕ (Bool × Fin n)

def starAdj {n : ℕ} : StarVertex n → StarVertex n → Prop
  | .inl a, .inl b => a ≠ b
  | .inl a, .inr b => a = b.1
  | .inr b, .inl a => a = b.1
  | .inr _, .inr _ => False

def doubleStar (n : ℕ) : SimpleGraph (StarVertex n) where
  Adj := starAdj
  symm := ⟨by
    rintro (a|b) (c|d) h
    · exact Ne.symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (a|b)
    · exact fun h => h rfl
    · exact fun h => h⟩

def spine (n : ℕ) : Finset (StarVertex n) := {.inl false, .inl true}

def leaves (n : ℕ) : Finset (Finset (StarVertex n)) :=
  univ.image (fun t : Bool × Fin n => ({.inr t} : Finset (StarVertex n)))

def starParts (n : ℕ) := insert (spine n) (leaves n)

end PottsCover
-- END SHARED DEFINITIONS
