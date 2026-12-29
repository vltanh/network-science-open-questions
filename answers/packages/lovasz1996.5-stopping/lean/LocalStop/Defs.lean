module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace LocalStop

variable {V : Type}

def rare (p q δ : ℝ) : ℝ := ((1 - δ/2)*p/q - (1-δ))/δ

def centered (f : ℝ) : ℝ := (f-1/2)/(1-2*(1/8))

def rest (M : V → V → ℝ) (x y : V) : ℝ :=
  8*M x y - if x=y then 7 else 0

def pathBias (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1-2/d
  | n+2 => ((d-2)*pathBias d (n+1) - pathBias d n)/(d-1)

end LocalStop
-- END SHARED DEFINITIONS
