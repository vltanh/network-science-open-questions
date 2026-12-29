module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Renewal

/-- Sets of the prescribed size whose cells have a common color. -/
def groups {I J : Type} (S : Finset I) (c : I → J) (k : ℕ) : Finset (Finset I) :=
  (S.powersetCard k).filter (fun t => ∃ j, ∀ i ∈ t, c i = j)

/-- Stretched exponential scale of a volume tail, on the logarithmic scale. -/
def stretched (q : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ b c : ℝ, 0 < b → b < a → a < c →
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp (-((n : ℝ) ^ c)) ≤ q n ∧ q n ≤ Real.exp (-((n : ℝ) ^ b))

end Renewal
-- END SHARED DEFINITIONS
