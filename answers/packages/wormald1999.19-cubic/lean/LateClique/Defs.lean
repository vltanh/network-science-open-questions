module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace LateClique

/-- Probability of fewer than three arrivals. -/
def miss (z : ℝ) : ℝ := (1 + z + z^2/2) / Real.exp z

/-- Cutoff for the clock run at speed equal to the active count minus three. -/
def budget (m : ℝ) : ℝ := Real.log m + 2 * Real.log (Real.log m) + 8

/-- Contribution from a reservation, with a bound on the ordinary duration. -/
def reserve (m T : ℝ) : ℝ :=
  m^4/24 * Real.exp (-(4 * budget m + 18 * T)) * (1/2 - m * miss (budget m))

end LateClique
-- END SHARED DEFINITIONS
