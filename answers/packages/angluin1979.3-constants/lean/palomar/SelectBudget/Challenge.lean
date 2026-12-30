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

open SelectBudget
open scoped Classical

namespace SelectBudgetChallenge

theorem transfer {X I : Type} (A B : Finset X) (σ : X → X) (w : X → ℝ)
    (L : X → Finset I) (d : X → I → ℝ) (a : ℝ)
    (hw : ∀ x ∈ B, 0 ≤ w x) (hi : Set.InjOn σ A) (hm : ∀ x ∈ A, σ x ∈ B)
    (hd : ∀ x ∈ A, ∀ i ∈ L x, 0 < d x i)
    (ha : ∀ x ∈ A, ∑ i ∈ L x, 1 / d x i ≤ a)
    (hc : ∀ x ∈ A, w x * (∏ i ∈ L x, d x i) ≤
      w (σ x) * ∏ i ∈ L x, (d x i + 1)) :
    ∑ x ∈ A, w x ≤ exp a * ∑ x ∈ B, w x := by sorry

theorem favorite {V : Type} (R : Finset V) (f : V → ℝ) (k : ℕ)
    (v : V) (hv : v ∈ R) (hf : ∀ i ∈ R, 0 ≤ f i) (hm : ∀ i ∈ R, f i ≤ f v) :
    (k:ℝ) * (∑ s ∈ R.powersetCard k, ∏ j ∈ s, f j) ≤
      R.card * ∑ s ∈ R.powersetCard k, if v ∈ s then (∏ j ∈ s, f j) else 0 := by sorry

theorem weights (m : GoalKind) (j : ℕ) :
    1 ≤ weight m (j+1) ∧ weight m (j+1) ≤ rate m j ∧
    rate m j * (weight m (j+1) - weight m j) = weight m (j+1) ∧
    (m = .matching → (j:ℝ)+1 ≤ weight m (j+1)^2 ∧
      weight m (j+1)^2 ≤ 2*(j:ℝ)+1) := by sorry

theorem upper (m : GoalKind) (D : ℝ) (hD : 1 ≤ D)
    (p : ℕ → ℕ → ℝ) (hp : valid p) (t j : ℕ)
    (h : ∀ s i, i < j → rate m i / D ≤ p s i) :
    survival p t j ≤ scale m D t j := by sorry

theorem lower (m : GoalKind) (D : ℝ) (hD : 1 ≤ D)
    (p : ℕ → ℕ → ℝ) (hp : valid p) (t j k : ℕ) (hk : k ≤ j)
    (h : ∀ s i, i < k → p s i ≤ rate m i / D)
    (hc : ∀ i, i < k → rate m i ≤ D) :
    scale m D t k / (1 + scale m D t k) ≤ survival p t j := by sorry

theorem meanProduct {V : Type} (f : V → ℝ) (s : Finset V)
    (hf : ∀ i ∈ s, 0 ≤ f i) (k : ℕ) (hk : k ≤ s.card) :
    draw f s k ≤ ((∑ i ∈ s, f i) / (s.card : ℝ))^k := by sorry

theorem noMarks {V : Type} (q : V → ℝ) (s : Finset V)
    (hq : ∀ i ∈ s, q i ≤ 1) (k : ℕ) (hk : k ≤ s.card) :
    draw (fun i => 1 - q i) s k ≤ exp (-(k:ℝ) * (∑ i ∈ s, q i) / s.card) := by sorry

end SelectBudgetChallenge
