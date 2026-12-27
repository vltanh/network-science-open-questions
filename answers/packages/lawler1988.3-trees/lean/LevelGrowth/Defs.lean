module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace LevelGrowth

/-- A tree of words closed under deleting either endpoint. The parent
    removes the first letter. The other deletion gives factor closure. -/
structure WordTree (α : Type) where
  level : ℕ → Finset (List α)
  root : level 0 = {[]}
  size : ∀ n w, w ∈ level n → w.length = n
  parent : ∀ n a w, a :: w ∈ level (n + 1) → w ∈ level n
  trim : ∀ n a w, w ++ [a] ∈ level (n + 1) → w ∈ level n

variable {α : Type}

def WordTree.vertex (T : WordTree α) (w : List α) : Prop := w ∈ T.level w.length

/-- Descendants include the specified word itself. -/
def WordTree.below (T : WordTree α) (u : List α) : Set (List α) :=
  {x | T.vertex x ∧ ∃ v, x = v ++ u}

/-- At each vertex an injection of the descendant tree into the whole
    tree sends its root to the empty word and preserves and reflects
    the directed edges with their letter labels. -/
def WordTree.SubCayley (T : WordTree α) : Prop :=
  ∀ u, T.vertex u → ∃ f : List α → List α,
    f u = [] ∧ Set.InjOn f (T.below u) ∧ Set.MapsTo f (T.below u) {x | T.vertex x} ∧
    ∀ x ∈ T.below u, ∀ y ∈ T.below u, ∀ a, f y = a :: f x ↔ y = a :: x

/-- A common set of q letters gives children at every vertex. -/
def WordTree.Fertile (T : WordTree α) (q : ℕ) : Prop :=
  ∃ i : Fin q ↪ α, ∀ n w, w ∈ T.level n → ∀ a, i a :: w ∈ T.level (n + 1)

def Realizes (q : ℕ) (c : ℕ → ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (T : WordTree α),
    T.SubCayley ∧ T.Fertile q ∧ ∀ n, (T.level n).card = c n

def delta (f : ℕ → ℝ) (n : ℕ) : ℝ := f (n + 1) - f n

end LevelGrowth
-- END SHARED DEFINITIONS
