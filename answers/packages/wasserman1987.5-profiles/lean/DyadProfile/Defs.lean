module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace DyadProfile

variable {S I : Type} [Fintype S]

/-- Probability vectors on the states of an oriented dyad. -/
def Law (p : S → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- The second vector assigns mass to every state used by the first. -/
def Covers (p q : S → ℝ) : Prop := ∀ a, 0 < p a → 0 < q a

/-- Finite divergence, used as a score only on covered profiles. -/
def kl (p q : S → ℝ) : ℝ := ∑ a, p a * (log (p a) - log (q a))

/-- Squared distance of the square roots, without a factor of one half. -/
def gap (p q : S → ℝ) : ℝ := ∑ a, (√(p a) - √(q a))^2

/-- Weighted loss on a family of empirical profiles. -/
def loss [Fintype I] (w : I → ℝ) (p q : I → S → ℝ) : ℝ :=
  ∑ i, w i * kl (p i) (q i)

/-- Total squared distance on one actor row, with a common dummy diagonal. -/
def row [Fintype I] (p q : I → I → S → ℝ) (i : I) : ℝ :=
  ∑ t, gap (p i t) (q i t)

/-- Distinguish two actors by their laws against all other actors. -/
def spread [Fintype I] (p : I → I → S → ℝ) (i j : I) : ℝ :=
  ∑ t, if t = i ∨ t = j then 0 else gap (p i t) (p j t)

/-- Likelihood on independent observations, one orientation per unordered dyad. -/
def mass [Fintype I] (p : I → S → ℝ) (x : I → S) : ℝ := ∏ i, p i (x i)

end DyadProfile
