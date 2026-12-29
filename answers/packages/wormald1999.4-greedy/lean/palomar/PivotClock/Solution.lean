module

public import PivotClock.Clock

public section
open Finset Real MeasureTheory
open PivotClock
open scoped Classical

namespace PivotClockChallenge

theorem transport (n : ℕ) (x : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (h w : ℝ → ℝ)
    (t y q r a : ℝ) (hw : w t ≠ 0) (hx : ∀ k < n, HasDerivAt (x k) (v k) t)
    (hh : HasDerivAt h (q / w t) t) (hd : HasDerivAt w (-(1+r)*q / w t) t)
    (hp : let z := moving h w y t
      series n v z = -a + q / (w t)^2 * (r - (1+r)*z) * slope n (fun k => x k t) z) :
    HasDerivAt (fun s => series n (fun k => x k s) (moving h w y s)) (-a) t := by
  exact PivotClock.transport n x v h w t y q r a hw hx hh hd hp

theorem initial (d : ℕ) (h : ℝ) (hd : 0 < d) (hh : 0 ≤ h) (hu : h ≤ d / 2) :
    base d h - 4 ≤ (d : ℝ) * (1 - h / d)^(d-1) := by
  exact PivotClock.initial d h hd hh hu

theorem lowTilt (R w u : ℝ) (k : ℕ) (hr : 6 ≤ R) (hw : R^4 / 2 ≤ w)
    (he : u ≤ 1) (hk : k / w ≤ 1 - 2/R) :
    1 ≤ exp (rad R - R^2/2) * negTilt R w u k := by
  exact PivotClock.lowTilt R w u k hr hw he hk

theorem highTilt (R w u : ℝ) (k : ℕ) (hr : 6 ≤ R) (hw : R^4 / 2 ≤ w)
    (he : u ≤ 1) (hk : 1 + 2/R ≤ k / w) :
    k / w ≤ (2 * exp (-rad R - R^2/2)) * posTilt R w u k := by
  exact PivotClock.highTilt R w u k hr hw he hk

theorem localCost (R j w u v : ℝ) (k : ℕ) (hr : 6 ≤ R) (hj : 0 ≤ j)
    (hw : R^4/2 ≤ w) (he : u ≤ 1) (hv : j ≤ v) (hm : v ≤ w) :
    |1 - k / w| ≤ 2/R + pen R w u k ∧
    debit w v k ≤ exp (-j/3) * (k / w) + pen R w u k := by
  exact PivotClock.localCost R j w u v k hr hj hw he hv hm

theorem windowBound (R j T H B : ℝ) (hr : 6 ≤ R) (hj : 0 ≤ j)
    (hw : Window R j T H B) (hh : H ≤ 1) :
    |T - H| ≤ 5/R ∧ B ≤ exp (-j/3) + 1/R := by
  exact PivotClock.windowBound R j T H B hr hj hw hh

theorem sumBound (n : ℕ) (R T H B : ℕ → ℝ)
    (hr : ∀ j < n, 6 * exp (j/4) ≤ R j)
    (hw : ∀ j < n, Window (R j) j (T j) (H j) (B j)) (hh : ∀ j < n, H j ≤ 1) :
    |(∑ j ∈ range n, T j) - ∑ j ∈ range n, H j| ≤ 5 ∧ (∑ j ∈ range n, B j) ≤ 5 := by
  exact PivotClock.sumBound n R T H B hr hw hh

theorem clock (d n : ℕ) (R T H B : ℕ → ℝ) (w h z : ℝ)
    (hd : 0 < d) (hp : 0 ≤ h) (he : h = ∑ j ∈ range n, H j)
    (hr : ∀ j < n, 6 * exp (j/4) ≤ R j)
    (hw : ∀ j < n, Window (R j) j (T j) (H j) (B j)) (hh : ∀ j < n, H j ≤ 1)
    (hb : (d : ℝ) * (1 - h / d)^(d-1) = w + ∑ j ∈ range n, B j)
    (ha : 1296 ≤ base d h) (hs : base d h = 1296 ∨ 2*w ≤ base d h)
    (hz : 0 ≤ z) (ht : z ≤ base d h) :
    base d h = 1296 ∧ 2*w > base d h ∧
    |(∑ j ∈ range n, T j) + z - log d| ≤ 1301 := by
  exact PivotClock.clock d n R T H B w h z hd hp he hr hw hh hb ha hs hz ht

end PivotClockChallenge
