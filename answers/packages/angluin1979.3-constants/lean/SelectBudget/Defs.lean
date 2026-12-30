module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace SelectBudget

/-- The two deficit conventions. -/
inductive GoalKind | path | matching

/-- Number of fresh targets for a deficit of j+1. -/
def rate (m : GoalKind) (j : ℕ) : ℝ :=
  match m with
  | .path => j + 1
  | .matching => 2*j + 1

/-- Normalized eigenfunction for a matching deficit. -/
def oddWeight : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | j+2 => oddWeight (j+1) * (2*(j:ℝ)+3)/(2*(j:ℝ)+2)

/-- Weight of the deficit. -/
def weight (m : GoalKind) (j : ℕ) : ℝ :=
  match m with
  | .path => j
  | .matching => oddWeight j

/-- Probability of positive deficit after t calls. The drop probabilities
are indexed by the remaining horizon minus one and current deficit minus one. -/
def survival (p : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | 0, _+1 => 1
  | t+1, j+1 => p t j * survival p t j + (1-p t j) * survival p t (j+1)

/-- Conditional probability bounds for one-step drops. -/
def valid (p : ℕ → ℕ → ℝ) : Prop := ∀ t i, 0 ≤ p t i ∧ p t i ≤ 1

/-- Decaying weight at a given denominator. -/
def scale (m : GoalKind) (D : ℝ) (t j : ℕ) : ℝ := (1 - 1/D)^t * weight m j

/-- Expected product for sequential uniform draws without replacement. -/
def draw {V : Type} (f : V → ℝ) (s : Finset V) : ℕ → ℝ
  | 0 => 1
  | k+1 => (∑ i ∈ s, f i * draw f (s.erase i) k) / s.card

end SelectBudget
-- END SHARED DEFINITIONS
