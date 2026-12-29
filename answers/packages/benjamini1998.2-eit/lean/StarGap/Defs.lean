module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace StarGap

/-- Weight of a particular star configuration with a open and b closed ports. -/
def weight (a b : ℕ) (r s : ℝ) : ℝ := r^a * (1-r)^b - s * (-1)^a

/-- Total mass with a ports forced open, b forced closed and n free. -/
def cyl (a b n : ℕ) (r s : ℝ) : ℝ :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * weight (a+k) (b+(n-k)) r s

/-- Inclusion and exclusion for hitting the source and target groups. -/
def joinMass (a b c : ℕ) (r s : ℝ) : ℝ :=
  1 - cyl 0 a (b+c) r s - cyl 0 b (a+c) r s + cyl 0 (a+b) c r s

/-- Weighted mixture of normalized path indicators. -/
def mix {I Ω : Type} [Fintype I] (μ : I → ℝ) (Y : I → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i, μ i * Y i x

end StarGap
-- END SHARED DEFINITIONS
