module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Occupation

variable {V : Type} [Fintype V]

def mass (p : V → ℝ) (E : Set V) : ℝ := ∑ i, if i ∈ E then p i else 0

def cost (p q : V → ℝ) : ℝ := ∑ i, q i * Real.log (q i / p i)

def act (P : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ := ∑ y, P x y * f y

def noise (π : V → ℝ) (P : V → V → ℝ) (g : V → ℝ) : ℝ :=
  ∑ x, π x * ∑ y, P x y * (g y - act P g x) ^ 2

end Occupation
-- END SHARED DEFINITIONS
