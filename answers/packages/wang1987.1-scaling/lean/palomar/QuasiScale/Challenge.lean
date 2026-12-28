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

open QuasiScale
open scoped Classical

namespace QuasiScaleChallenge

theorem singular :
    let z : V := (11/75-1/4, 4/75-1/4)
    let y := scale true (start z)
    pos (start z) ∧ y.1 = 11/12 ∧ y.2.1 = 1/12 ∧ y.2.2 = 7/15 ∧
      1-(y.1+y.2.1) = 0 ∧ ¬ safe true z := by sorry

theorem derivative (fast : Bool) :
    (∃ l : V →L[ℝ] V, HasFDerivAt (cycle fast) l 0 ∧ ∀ z, l z = linear fast z) ∧
    cycle fast 0 = 0 ∧ ∀ᶠ z in nhds (0 : V), safe fast z := by sorry

theorem regularBound (z y : V) (h : ‖y - linear false z‖ ≤ 1/400 * ‖z‖) :
    ‖y‖ ≤ 31/40 * ‖z‖ := by sorry

theorem quasiBound (z y : V) (hz : cone z) (h : ‖y - linear true z‖ ≤ 1/400 * ‖z‖) :
    cone y ∧ 39/50 * ‖z‖ ≤ ‖y‖ ∧ ‖y‖ ≤ 93/100 * ‖z‖ := by sorry

theorem reversal :
    ∃ r : ℝ, 0 < r ∧ ∀ z : V, cone z → ‖z‖ < r → ∀ k : ℕ,
      safe false (powers false z k) ∧ safe true (powers true z k) ∧
      ‖powers false z k‖ ≤ (31/40)^k * ‖z‖ ∧
      (39/50)^k * ‖z‖ ≤ ‖powers true z k‖ ∧
      ‖powers true z k‖ ≤ (93/100)^k * ‖z‖ := by sorry

theorem slower :
    ∃ r : ℝ, 0 < r ∧ ∀ z : V, cone z → ‖z‖ < r →
      Filter.Tendsto (powers false z) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (powers true z) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k => ‖powers false z k‖ / ‖powers true z k‖)
        Filter.atTop (nhds 0) := by sorry

theorem residue (c a : ℝ) :
    let C := c - (7/32)*a
    let A := (11/16)*a
    C - (7/10)*A = c - (7/10)*a := by sorry

theorem drift (s z : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hz : ∀ k, 0 ≤ z k)
    (hc : ∀ k, z (k+1) ≤ 9/10 * z k)
    (hs : ∀ k, |s (k+1) - s k| ≤ K*z k) (k : ℕ) :
    |s k - s 0| ≤ 10*K*(z 0 - z k) := by sorry

end QuasiScaleChallenge
