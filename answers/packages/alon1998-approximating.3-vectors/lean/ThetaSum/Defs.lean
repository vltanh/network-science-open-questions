module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Filter
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaSum

/-- An allocation at a common positive price per copy. -/
def Supports {n : ℕ} (p : Fin n → ℝ) (t : Fin n → ℕ) (l : ℝ) : Prop :=
  0 < l ∧ ∀ (i : Fin n) (a : ℕ),
    p i * √(a : ℝ) - l * a ≤ p i * √(t i : ℝ) - l * t i

/-- Total projection of the copies onto the handle. -/
def value {n : ℕ} (p : Fin n → ℝ) (t : Fin n → ℕ) : ℝ :=
  ∑ i, p i * √(t i : ℝ)

/-- A common upper bound for the excess over the continuous dual score. -/
def Fits (c e : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → e ≤ (c - j)^2 / (4 * (j : ℝ))

/-- Euclidean scalar product in real coordinates. -/
def pair {α : Type} [Fintype α] (u v : α → ℝ) : ℝ :=
  ∑ i, u i * v i

/-- Copies indexed by their parent and local index. -/
abbrev Copies {n : ℕ} (t : Fin n → ℕ) := Σ i, Fin (t i)

/-- Each copy has a shared direction and a centered private coordinate. -/
def lift {n : ℕ} {α : Type} (u : Fin n → α → ℝ) (t : Fin n → ℕ)
    (a : Copies t) : α ⊕ Copies t → ℝ :=
  Sum.elim (fun i => u a.1 i / √(t a.1 : ℝ))
    (fun b => (if a = b then 1 else 0) - (if a.1 = b.1 then 1 / (t a.1 : ℝ) else 0))

end ThetaSum
