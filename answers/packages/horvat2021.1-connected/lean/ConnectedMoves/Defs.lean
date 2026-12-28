module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ConnectedMoves


/-- The component entries are the strict records in order along the cut chain. -/
def records (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: l => if m < a then a :: records a l else records m l

/-- Each segment starts with the largest marked label on it. -/
def segments (m : ℕ) : List (ℕ × List ℕ) → Prop
  | [] => True
  | (a,t) :: l => m < a ∧ (∀ b ∈ t, b ≤ a) ∧ segments a l

/-- Consecutive ordered links, including the link from the initial label. -/
def arrows {V : Type} (x : V) : List V → Finset (V × V)
  | [] => ∅
  | y :: l => insert (x,y) (arrows y l)

/-- Adjacent transpositions inside a path, with permissions at the ends. -/
inductive Moves {V : Type} (left right : V → Prop) : List V → List V → Prop where
  | stay (l) : Moves left right l l
  | join {a b c} : Moves left right a b → Moves left right b c → Moves left right a c
  | exchange (s : List V) (x y : V) (t : List V) :
      (s ≠ [] ∨ left y) → (t ≠ [] ∨ right x) →
      Moves left right (s ++ x :: y :: t) (s ++ y :: x :: t)

/-- A list of addresses covering every unequal entry. -/
def Close {V : Type} (r : ℕ) (A B : V → V → Bool) :=
  ∃ a : Fin r → V × V, ∀ x y, A x y ≠ B x y → (x,y) ∈ Set.range a

/-- Neighbors in a prescribed set. -/
def row {V : Type} (E : V → V → Prop) (Z : Finset V) (x : V) :=
  Z.filter (fun z => E x z)

/-- An initial split factor with clique A and independent set B. -/
def Factor {V : Type} (E : V → V → Prop) (A B : Finset V) : Prop :=
  A.Nonempty ∧ Disjoint A B ∧
  (∀ x ∈ A, ∀ y, y ∉ B → x ≠ y → E x y) ∧
  (∀ x ∈ B, ∀ y, E x y → y ∈ A)

/-- Total counting energy on a directed list. -/
def cost {I : Type} [Fintype I] (x : I → ℝ) := ∑ i, x i ^ 2

/-- Number of uses of a directed move, including its position on a route. -/
def uses {I J : Type} [Fintype I] {k : ℕ} (w : I → Fin k → J) (j : J) :=
  (univ.filter (fun a : I × Fin k => w a.1 a.2 = j)).card

end ConnectedMoves
