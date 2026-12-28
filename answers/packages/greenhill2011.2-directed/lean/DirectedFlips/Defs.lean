module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DirectedFlips


/-- Exchange the successors of a pair of vertices. -/
def exchange {V : Type} (f : V → V) (a b t : V) : V :=
  if t = a then f b else if t = b then f a else f t

/-- Weak connectivity in terms of cuts. -/
def Connected {V : Type} (G : V → V → Prop) : Prop :=
  ∀ side : V → Bool, (∀ i j, G i j → side i = side j) → ∀ i j, side i = side j

/-- Predecessors of a vertex, from a finite set of successors at each vertex. -/
def column {V : Type} [Fintype V] (A : V → Finset V) (x : V) : Finset V :=
  univ.filter fun i => x ∈ A i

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

/-- Matrices agreeing except on a square indexed by at most r vertices. -/
def Close {V : Type} (r : ℕ) (A B : V → V → Bool) :=
  ∃ a : Fin r → V, ∀ x y, A x y ≠ B x y → x ∈ Set.range a ∧ y ∈ Set.range a

/-- Total counting energy on a directed list. -/
def cost {I : Type} [Fintype I] (x : I → ℝ) := ∑ i, x i ^ 2

/-- Number of uses of a directed move, including its position on a route. -/
def uses {I J : Type} [Fintype I] {k : ℕ} (w : I → Fin k → J) (j : J) :=
  (univ.filter (fun a : I × Fin k => w a.1 a.2 = j)).card

end DirectedFlips
