module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TraceSums

/-- The total surviving mass of a substochastic transition after t steps. -/
def survival {V : Type} [Fintype V] (P : V → V → ℝ) : ℕ → V → ℝ
  | 0, _ => 1
  | n+1, x => ∑ y, P x y * survival P n y

/-- Scaled discrepancy through order r at n = 2^m and k = m². -/
def sample (S : ℕ → Polynomial ℝ) (c : ℝ) (r m : ℕ) : ℝ :=
  ∑ i ∈ range (r+1), ((2:ℝ)^m)^(r-i) *
    ((S i).eval ((m:ℝ)^2) - if i = 0 then c else 0)

end TraceSums
-- END SHARED DEFINITIONS
