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

open PottsCover
open scoped Classical

namespace PottsCoverChallenge

theorem accounting {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V) :
    (∑ v ∈ C, slack G g C v) = 2 * score G g C := by sorry

theorem inequalities {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V)
    (hd : Dense G g C) :
    (∀ v ∈ C, 0 ≤ slack G g C v) ∧
    ∀ u ∈ C, ∀ v ∈ C, G.Adj u v → 2 * (1-g) ≤ slack G g C u + slack G g C v := by sorry

theorem spanning {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V)
    (hg : 0 < g) (hd : Dense G g C) :
    2 * (C.card - (1 : ℝ)) ≤ arcs G C C := by sorry

theorem blockCost {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V)
    (hg : 0 < g) (hlt : g < 1) (hd : Dense G g C) :
    (1-g) * (∑ v ∈ C, price G g C v) ≤ 2 * score G g C := by sorry

theorem vertexCover {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℝ)
    (P : Finset (Finset V)) (hg : 0 < g) (hlt : g < 1)
    (hp : IsPartition P) (hd : ∀ C ∈ P, Dense G g C) (hn : NodeOptimal G g P) :
    CostBound G g P := by sorry

theorem subsetCover {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℝ)
    (P : Finset (Finset V)) (hg : 0 < g) (hlt : g < 1)
    (hp : IsPartition P) (hs : SubsetOptimal G g P) :
    CostBound G g P := by sorry

theorem charge {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℝ)
    (Q : Finset (Finset V)) (x : V → ℝ) (hg : 0 ≤ g) (hlt : g ≤ 1)
    (hq : IsPartition Q) (hx : Covers G x) :
    quality G g Q ≤ (1-g) * ∑ v, deg G univ v * x v := by sorry

theorem comparison {V : Type} [Fintype V] (G : SimpleGraph V) (g Δ : ℝ)
    (P Q : Finset (Finset V)) (hg : 0 ≤ g) (hlt : g ≤ 1)
    (hq : IsPartition Q) (hc : CostBound G g P) (hΔ : 0 ≤ Δ)
    (hb : ∀ v, deg G univ v ≤ Δ) :
    quality G g Q ≤ 2 * Δ * quality G g P := by sorry

theorem returned {V : Type} (G : SimpleGraph V) (g : ℝ) (C : Finset V)
    (hg : 0 < g) (hd : Dense G g C) :
    (∑ v ∈ C, price G g C v) + arcs G C C ≤
      2 * ∑ v ∈ C, deg G C v * price G g C v := by sorry

theorem budget {V : Type} [Fintype V] (G : SimpleGraph V) (g : ℝ)
    (P : Finset (Finset V)) (hg : 0 < g) (hlt : g < 1)
    (hp : IsPartition P) (hd : ∀ C ∈ P, Dense G g C) (hn : NodeOptimal G g P) :
    ∃ x : V → ℝ, Covers G x ∧ (1-g) * (∑ v, x v) ≤ 2 * quality G g P ∧
      arcs G univ univ ≤ ∑ v, (2 * deg G univ v - 1) * x v := by sorry

theorem edgeFloor {V : Type} [Fintype V] (G : SimpleGraph V) (g Δ : ℝ)
    (P Q : Finset (Finset V)) (hg : 0 < g) (hlt : g < 1)
    (hp : IsPartition P) (hd : ∀ C ∈ P, Dense G g C) (hn : NodeOptimal G g P)
    (hq : IsPartition Q) (hΔ : 1 ≤ Δ) (hb : ∀ v, deg G univ v ≤ Δ) :
    quality G g Q ≤ (1-g) * (arcs G univ univ / 2) ∧
      (1-g) * (arcs G univ univ / 2) ≤ (2 * Δ - 1) * quality G g P := by sorry

theorem sharp (g : ℝ) (hg : 1/2 ≤ g) (hlt : g < 1) :
    IsPartition pathParts ∧ SubsetOptimal path g pathParts ∧
    quality path g pathParts = 1-g ∧ ∀ x, Covers path x → 2 ≤ ∑ v, x v := by sorry

theorem exactFloor (n : ℕ) (g : ℝ) (hg : 1/2 ≤ g) (hlt : g < 1) :
    IsPartition (starParts n) ∧ SubsetOptimal (doubleStar n) g (starParts n) ∧
    (∀ v, deg (doubleStar n) univ v ≤ (n:ℝ)+1) ∧
    deg (doubleStar n) univ (.inl true) = (n:ℝ)+1 ∧
    arcs (doubleStar n) univ univ / 2 = 2*(n:ℝ)+1 ∧
    quality (doubleStar n) g (starParts n) = 1-g := by sorry

end PottsCoverChallenge
