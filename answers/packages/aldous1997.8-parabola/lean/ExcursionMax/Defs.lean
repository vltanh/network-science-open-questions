module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ExcursionMax

def F (t x : ℝ) := ((x - t)^3 + t^3) / 6

def C (t : ℝ) := 800 * max t 0 ^ 3 / 3

def alt (n k : ℕ) : ℝ := ∑ j ∈ range (k+1), (-1 : ℝ)^j * n.choose j

def moment (p : ℕ → ℝ) (j : ℕ) : ℝ := ∑' n : ℕ, p n * n.choose j

def cdfSum (p : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ range (k+1), (-1 : ℝ)^j * moment p j

end ExcursionMax
-- END SHARED DEFINITIONS
