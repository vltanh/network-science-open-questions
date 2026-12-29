module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace HyperbolicIsing

def bilinear {I : Type} [Fintype I] (p f g : I → ℝ) : ℝ :=
  ∑ i, p i * (f i * g i)

def incr {I : Type} (f : ℕ → I → ℝ) (k : ℕ) (i : I) : ℝ := f (k+1) i - f k i

end HyperbolicIsing
-- END SHARED DEFINITIONS
