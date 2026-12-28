module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Abel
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

namespace FlipComparison


/-- Total squared displacement. -/
def sumSquares {X : Type} [Fintype X] (x : X → ℝ) : ℝ := ∑ i, x i ^ 2

/-- The fibre above a particular image. -/
def over {I X : Type} [Fintype I] (p : I → X) (x : X) :=
  univ.filter (fun i => p i = x)

/-- Both orientations of a simple graph, with an edge value fixed by reversal. -/
structure Arcs (E V : Type) where
  tail : E → V
  rev : E → E
  inv : Function.Involutive rev
  val : E → ℝ
  symm : ∀ e, val (rev e) = val e

/-- Sum of ordered adjacent differences, grouped by common tail. -/
def starCost {E V : Type} [Fintype E] (a : Arcs E V) :=
  ∑ e, ∑ j ∈ over a.tail (a.tail e), (a.val e - a.val j)^2

/-- Formal addition of the undirected edge with endpoints x and y. -/
def edge {V : Type} (x y : V) : V → V → ℝ :=
  fun i j => if (x = i ∧ y = j) ∨ (x = j ∧ y = i) then 1 else 0

def mark {V : Type} (H : V → V → ℝ) (b x y : V) :=
  H - edge x y + edge b x + edge b y

def swap {V : Type} (G : V → V → ℝ) (a b c w : V) :=
  G - edge a b - edge c w + edge a c + edge b w

/-- A valid flip of a zero-one adjacency matrix. -/
def Legal {V : Type} (G : V → V → ℝ) (a b c w : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ w ∧ b ≠ c ∧ b ≠ w ∧ c ≠ w ∧
    G a b = 1 ∧ G b c = 1 ∧ G c w = 1 ∧ G a c = 0 ∧ G b w = 0

/-- Contributions of row i at a fixed step of a finite martingale. -/
def combined {I : Type} [Fintype I] (g : I → ℝ) := ∑ i, g i

/-- Energy of a subcollection of pair resampling errors. -/
def selected {I : Type} [Fintype I] (b : I → Prop) (x : I → ℝ) : ℝ :=
  ∑ i, if b i then x i ^ 2 else 0

/-- One step on densities written with the output state first. -/
def step {X : Type} [Fintype X] (P : X → X → ℝ) (f : X → ℝ) (x : X) :=
  ∑ y, P x y * f y

/-- A weighted one-step codegree contribution. -/
def correction {I : Type} [Fintype I] (v u : I → ℝ) := ∑ i, v i * u i

end FlipComparison
