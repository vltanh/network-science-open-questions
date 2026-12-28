module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RamanujanQuotients

variable {G I : Type} [Group G]

/-- A bipartite labelled Cayley graph and a left involution exchanging the parts. -/
structure Fold (G I : Type) [Group G] where
  side : G → Bool
  h : G
  s : I → G
  hh : h * h = 1
  swap : ∀ x, side (h * x) = !(side x)
  cross : ∀ x i, side (x * s i) = !(side x)

/-- Representatives from one color class. -/
abbrev Part (D : Fold G I) := {x : G // D.side x = false}

/-- Take the representative of the orbit under left multiplication by h. -/
def project (D : Fold G I) (x : G) : Part D :=
  if hx : D.side x = false then ⟨x,hx⟩ else
    ⟨D.h * x, by rw [D.swap]; cases e : D.side x <;> simp_all⟩

/-- Lift a representative to a specified side. -/
def decode (D : Fold G I) (x : Part D) (b : Bool) : G :=
  if b then D.h * x.1 else x.1

/-- A labelled neighbor in the quotient. -/
def step (D : Fold G I) (x : Part D) (i : I) : Part D :=
  project D (x.1 * D.s i)

/-- Right word product in the original group. -/
def value (D : Fold G I) (w : List I) : G := (w.map D.s).prod

/-- Endpoint after reading the labels in order. -/
def walk (D : Fold G I) (x : Part D) (w : List I) : Part D :=
  w.foldl (step D) x

/-- Every point can reach every other by a labelled walk. -/
def spans (D : Fold G I) := ∀ x y : G, ∃ w : List I, x * value D w = y

/-- A real eigenfunction for the labelled adjacency sum. -/
def mode {V : Type} [Fintype I] (a : V → I → V) (f : V → ℝ) (z : ℝ) :=
  ∀ x, ∑ i, f (a x i) = z * f x

/-- Bound for adjacency eigenvectors with sum zero separately on each part. -/
def relative [Fintype G] [Fintype I] (D : Fold G I) (R : ℝ) :=
  ∀ (f : G → ℝ) (z : ℝ), f ≠ 0 →
    (∀ b : Bool, ∑ x : G, (if D.side x = b then f x else 0) = 0) →
    mode (fun x i => x * D.s i) f z → |z| ≤ R

/-- Rooted fixed points for a word. -/
abbrev roots (D : Fold G I) (w : List I) :=
  {x : Part D // walk D x w = x}

/-- Elements conjugating the word product to the involution. -/
abbrev solutions (D : Fold G I) (w : List I) :=
  {x : G // x * value D w = D.h * x}

/-- The centralizer as a finite set of group elements. -/
abbrev commuting (D : Fold G I) :=
  {x : G // x * D.h = D.h * x}

/-- The residue classes providing positive three-square candidates. -/
def suitable (m : ℕ) := m % 4 = 2 ∨ m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5

end RamanujanQuotients
