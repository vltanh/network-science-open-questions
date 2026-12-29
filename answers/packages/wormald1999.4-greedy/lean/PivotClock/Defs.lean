module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset Real MeasureTheory
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace PivotClock

def series (n : ℕ) (x : ℕ → ℝ) (z : ℝ) := ∑ k ∈ range n, x k * z^k

def slope (n : ℕ) (x : ℕ → ℝ) (z : ℝ) := ∑ k ∈ range n, x k * k * z^(k-1)

def moving (h w : ℝ → ℝ) (y t : ℝ) := 1 + (h t - y) / w t

def rad (R : ℝ) := R^3 / 2

def negTilt (R w u : ℝ) (k : ℕ) := (1 - (rad R - 1 + u) / w)^k

def posTilt (R w u : ℝ) (k : ℕ) := (1 + (rad R + 1 - u) / w)^k

def pen (R w u : ℝ) (k : ℕ) :=
  exp (rad R - R^2 / 2) * negTilt R w u k +
    (2 * exp (-rad R - R^2 / 2)) * posTilt R w u k

def debit (w v : ℝ) (k : ℕ) := (k / w) * (1 - v / w)^(k-1)

def Window (R j T H B : ℝ) :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (w u v : Ω → ℝ) (k : Ω → ℕ),
    (∀ x, R^4 / 2 ≤ w x ∧ 0 ≤ u x ∧ u x ≤ 1 ∧ j ≤ v x ∧ v x ≤ w x) ∧
    Integrable (fun _ => (1:ℝ)) μ ∧
    Integrable (fun x => k x / w x) μ ∧
    Integrable (fun x => negTilt R (w x) (u x) (k x)) μ ∧
    Integrable (fun x => posTilt R (w x) (u x) (k x)) μ ∧
    Integrable (fun x => debit (w x) (v x) (k x)) μ ∧
    (∫ _x, (1:ℝ) ∂μ) = T ∧
    (∫ x, k x / w x ∂μ) = H ∧
    (∫ x, debit (w x) (v x) (k x) ∂μ) = B ∧
    (∫ x, negTilt R (w x) (u x) (k x) ∂μ) ≤ R^4 * exp (1 - rad R) ∧
    (∫ x, posTilt R (w x) (u x) (k x) ∂μ) ≤ R^4 * exp (1 + rad R)

def base (d : ℕ) (h : ℝ) := (d : ℝ) * exp (-h)

end PivotClock
-- END SHARED DEFINITIONS
