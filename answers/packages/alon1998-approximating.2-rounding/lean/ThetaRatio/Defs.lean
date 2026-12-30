module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Filter
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaRatio

/-- A finite rounding law. Sizes are divided by the cutoff and ordered edge
counts by its square. The penalty is the squared Gaussian threshold divided
by the coloring parameter minus two. -/
structure RoundLaw (q F B H : ℝ) where
  n : ℕ
  p : Fin n → ℝ
  s : Fin n → ℝ
  e : Fin n → ℝ
  penalty : ℝ
  mass : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1
  size : ∑ i, p i * s i = 2
  edges : ∀ i, 0 ≤ e i
  density : ∀ i, 1 ≤ s i → Real.exp (-H - 9) * (s i)^2 / 2 ≤ e i
  upper : ∑ i, p i * e i ≤ Real.exp (B - F - penalty + 3)
  tail : 2 * F ≤ (q - 2) * penalty + 2 * H + 16 * q

/-- At each integral coloring parameter either the order is small or a
finite rounding law is supplied. -/
def profile (F H : ℕ → ℝ) (Q : ℕ) : Prop :=
  F 2 ≤ H 2 + 10 ∧
  ∀ q : ℕ, 3 ≤ q → q ≤ Q →
    0 ≤ H q ∧
    ((q : ℝ) - 1) * (H (q-1) - H q) ≤ 2 ∧
    (F q ≤ H q + 6 * q ∨ Nonempty (RoundLaw q (F q) (F (q-1)) (H q)))

end ThetaRatio
