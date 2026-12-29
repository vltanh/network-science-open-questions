module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
namespace TreeSpheres

def pol (p q x u v : ℝ) : ℕ → ℝ
  | 0 => u
  | 1 => v
  | n+2 => (x * pol p q x u v (n+1) - q * pol p q x u v n) / p

def sphere (p q x : ℝ) := pol p q x 1 x

def B (p q x : ℝ) := pol p q x 1 (x / p)

def defect (p q x : ℝ) (d : ℕ) :=
  x * sphere p q x d - sphere p q x (d-1)

def ret (p q : ℝ) (d : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | n+1, 0 => ret p q d n 1
  | n+1, i+1 => if i+1 = d then ret p q d n i else
      p * ret p q d n (i+2) + q * ret p q d n i

def pass (p q x : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => p / (x - q * pass p q x i)

def clock (p q x : ℝ) (d : ℕ) :=
  2 / (x+1) * (B p q 1 (d-1) / B p q x (d-1))

def survive (r p q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, 0 => r * survive r p q n 0 + (1-r)*q * survive r p q n 1
  | n+1, k+1 => r * survive r p q n (k+1) +
      (1-r)*p * survive r p q n k + (1-r)*q * survive r p q n (k+2)

def discrepancy (Z : ℝ) (events : Set (ℝ × ℝ)) :=
  sSup ((fun z : ℝ × ℝ => |z.1 / Z - (z.1 + z.2)|) '' events)

end TreeSpheres
-- END SHARED DEFINITIONS
