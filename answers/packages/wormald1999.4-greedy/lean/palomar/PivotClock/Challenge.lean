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

open PivotClock
open scoped Classical

namespace PivotClockChallenge

theorem transport (n : ℕ) (x : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (h w : ℝ → ℝ)
    (t y q r a : ℝ) (hw : w t ≠ 0) (hx : ∀ k < n, HasDerivAt (x k) (v k) t)
    (hh : HasDerivAt h (q / w t) t) (hd : HasDerivAt w (-(1+r)*q / w t) t)
    (hp : let z := moving h w y t
      series n v z = -a + q / (w t)^2 * (r - (1+r)*z) * slope n (fun k => x k t) z) :
    HasDerivAt (fun s => series n (fun k => x k s) (moving h w y s)) (-a) t := by sorry

theorem initial (d : ℕ) (h : ℝ) (hd : 0 < d) (hh : 0 ≤ h) (hu : h ≤ d / 2) :
    base d h - 4 ≤ (d : ℝ) * (1 - h / d)^(d-1) := by sorry

theorem lowTilt (R w u : ℝ) (k : ℕ) (hr : 6 ≤ R) (hw : R^4 / 2 ≤ w)
    (hu : 0 ≤ u) (he : u ≤ 1) (hk : k / w ≤ 1 - 2/R) :
    1 ≤ exp (rad R - R^2/2) * negTilt R w u k := by sorry

theorem highTilt (R w u : ℝ) (k : ℕ) (hr : 6 ≤ R) (hw : R^4 / 2 ≤ w)
    (hu : 0 ≤ u) (he : u ≤ 1) (hk : 1 + 2/R ≤ k / w) :
    k / w ≤ (2 * exp (-rad R - R^2/2)) * posTilt R w u k := by sorry

theorem localCost (R j w u v : ℝ) (k : ℕ) (hr : 6 ≤ R) (hj : 0 ≤ j)
    (hw : R^4/2 ≤ w) (hu : 0 ≤ u) (he : u ≤ 1) (hv : j ≤ v) (hm : v ≤ w) :
    |1 - k / w| ≤ 2/R + pen R w u k ∧
    debit w v k ≤ exp (-j/3) * (k / w) + pen R w u k := by sorry

theorem windowBound (R j T H B : ℝ) (hr : 6 ≤ R) (hj : 0 ≤ j)
    (hw : Window R j T H B) (hh : H ≤ 1) :
    |T - H| ≤ 5/R ∧ B ≤ exp (-j/3) + 1/R := by sorry

theorem sumBound (n : ℕ) (R T H B : ℕ → ℝ)
    (hr : ∀ j < n, 6 * exp (j/4) ≤ R j)
    (hw : ∀ j < n, Window (R j) j (T j) (H j) (B j)) (hh : ∀ j < n, H j ≤ 1) :
    |(∑ j ∈ range n, T j) - ∑ j ∈ range n, H j| ≤ 5 ∧ (∑ j ∈ range n, B j) ≤ 5 := by sorry

theorem clock (d n : ℕ) (R T H B : ℕ → ℝ) (w h z : ℝ)
    (hd : 0 < d) (hp : 0 ≤ h) (he : h = ∑ j ∈ range n, H j)
    (hr : ∀ j < n, 6 * exp (j/4) ≤ R j)
    (hw : ∀ j < n, Window (R j) j (T j) (H j) (B j)) (hh : ∀ j < n, H j ≤ 1)
    (hb : (d : ℝ) * (1 - h / d)^(d-1) = w + ∑ j ∈ range n, B j)
    (ha : 1296 ≤ base d h) (hs : base d h = 1296 ∨ 2*w ≤ base d h)
    (hz : 0 ≤ z) (ht : z ≤ base d h) :
    base d h = 1296 ∧ 2*w > base d h ∧
    |(∑ j ∈ range n, T j) + z - log d| ≤ 1301 := by sorry

end PivotClockChallenge
