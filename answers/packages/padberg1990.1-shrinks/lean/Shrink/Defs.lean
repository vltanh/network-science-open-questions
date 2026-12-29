module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Shrink

variable {I : Type}

/-- Corollary 2.2 with a singleton witness, with the empty and full subsets. -/
def triangle (a b c x y : ℝ) : Prop :=
  (a ≤ c + x ∨ b ≤ c) ∧ (a ≤ c ∨ b ≤ c + y)

/-- The weighted star at the first endpoint. -/
def star (c : ℝ) (S : Finset I) (x : I → ℝ) := c + ∑ v ∈ S, x v

/-- Path bound for an edge of capacity c, using the other nodes in S. -/
def paths (c : ℝ) (S : Finset I) (x y : I → ℝ) := c + ∑ v ∈ S, min (x v) (y v)

/-- The path bound when a disjoint set of columns has been contracted. -/
def joined (c : ℝ) (S H : Finset I) (x y : I → ℝ) :=
  paths c S x y + min (∑ i ∈ H, x i) (∑ i ∈ H, y i)

/-- Half the boundary capacity less the edge to the distinguished node. -/
def gap (B : Finset I) (d h : I → ℝ) (e : ℝ) :=
  ((∑ i ∈ B, d i) - 2*e)/2 - ∑ i ∈ B, h i

end Shrink
-- END SHARED DEFINITIONS
