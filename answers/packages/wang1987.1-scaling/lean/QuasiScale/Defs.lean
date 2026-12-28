module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace QuasiScale

abbrev V := ℝ × ℝ

abbrev Table := ℝ × ℝ × ℝ

def start (z : V) : Table := (1/4+z.1, 1/4+z.2, 1/4-z.1-2*z.2)

def pos (y : Table) : Prop := 0 < y.1 ∧ 0 < y.2.1 ∧ 0 < y.2.2 ∧ y.1 + y.2.1 < 1

def scale (fast : Bool) (y : Table) : Table :=
  let e := (1/2)/(y.1+y.2.1)
  let f := (1/2)/(1-(y.1+y.2.1))
  (y.1 * (if fast then e*e else e),
    y.2.1 * (if fast then e*f else Real.sqrt (e*f)), y.2.2*f)

def safe (fast : Bool) (z : V) : Prop :=
  let y := start z
  let a := scale fast y
  let b := scale fast a
  pos y ∧ pos a ∧ pos b ∧ pos (scale fast b)

def cycle (fast : Bool) (z : V) : V :=
  let b := scale fast (scale fast (start z))
  let c := scale fast b
  let s := 1-b.1+3*(2*c.2.1+c.2.2)
  ((1-b.1)/s-1/4, 3*c.2.1/s-1/4)

def linear (fast : Bool) (z : V) : V :=
  if fast then ((z.1+z.2)/8,z.1/8+19*z.2/24)
  else (-(z.1+z.2)/32, 5*z.1/96+23*z.2/32)

def cone (z : V) := 0 ≤ z.1 ∧ z.1 ≤ z.2 ∧ 0 < z.2

def jet (f : V → ℝ) (b : ℝ) (d : V → ℝ) : Prop :=
  f 0 = b ∧ ∃ l : V →L[ℝ] ℝ, HasFDerivAt f l 0 ∧ ∀ z, l z = d z

def powers (fast : Bool) (z : V) (k : ℕ) := (cycle fast)^[k] z

end QuasiScale
-- END SHARED DEFINITIONS
