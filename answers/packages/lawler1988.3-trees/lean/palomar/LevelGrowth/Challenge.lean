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

/-!
# Prescribed polynomial factors in the growth of sub-Cayley trees

A finite-alphabet tree whose levels are closed under both endpoint
deletions has labelled descendant embeddings. A distinguished letter
controls the excess over ordinary branching. The resulting counts
realize every positive power correction with a prescribed coefficient
at each integer exponential rate at least two.
-/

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

open LevelGrowth Filter Topology
open scoped Classical

namespace LevelGrowthChallenge

variable {α : Type}

theorem subCayley (T : WordTree α) : T.SubCayley := by sorry

theorem marker (q : ℕ) (b : ℕ → ℕ) (hb : ∀ n, b (n + 1) ≤ q * b n) :
    ∃ c, Realizes q c ∧ c 0 = 1 ∧ ∀ n, c (n + 1) = q * c n + b n := by sorry

theorem exactProfile (q : ℕ) (c : ℕ → ℕ) (h₀ : c 0 = 1)
    (hm : ∀ n, q * c n ≤ c (n + 1))
    (hc : ∀ n, c (n + 2) - q * c (n + 1) ≤ q * (c (n + 1) - q * c n)) :
    Realizes q c := by sorry

theorem linear (q : ℕ) : Realizes q (fun n => q ^ n * (n + 1)) := by sorry

theorem product (q r : ℕ) (c d : ℕ → ℕ) (hc : Realizes q c) (hd : Realizes r d) :
    Realizes (q * r) (fun n => c n * d n) := by sorry

theorem roundProfile (q : ℕ) (hq : 2 ≤ q) (f : ℕ → ℝ)
    (hm : ∀ n, 0 ≤ delta f n) (hc : ∀ n, delta f (n + 1) ≤ delta f n) :
    ∃ c, Realizes q c ∧ ∀ n, (q : ℝ) ^ n * (1 + f n - f 0) ≤ (c n : ℝ) ∧
      (c n : ℝ) ≤ (q : ℝ) ^ n * (1 + f n - f 0) + ((q : ℝ) ^ n - 1) / (q - 1) := by sorry

theorem fractional (q : ℕ) (hq : 2 ≤ q) (A β : ℝ) (hA : 0 < A)
    (hβ : 0 < β) (h₁ : β ≤ 1) :
    ∃ c, Realizes q c ∧
      Tendsto (fun n : ℕ => (c n : ℝ) / ((q : ℝ) ^ n * (n : ℝ) ^ β)) atTop (𝓝 A) := by sorry

theorem growth (q : ℕ) (hq : 2 ≤ q) (A γ : ℝ) (hA : 0 < A) (hγ : 1 < γ) :
    ∃ (α : Type) (_ : Fintype α) (T : WordTree α), T.SubCayley ∧ T.Fertile q ∧
      Tendsto (fun n : ℕ => ((T.level n).card : ℝ) /
        ((q : ℝ) ^ n * (n : ℝ) ^ (γ - 1))) atTop (𝓝 A) := by sorry

end LevelGrowthChallenge
