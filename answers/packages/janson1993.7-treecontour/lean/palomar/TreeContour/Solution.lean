module

public import TreeContour.Phase

public section
open Finset
open TreeContour
open scoped Classical

namespace TreeContourChallenge

theorem scale (j l : ℕ) (c : ℝ) (hc : 0 < c) :
    dilate j l c * (2 * (l : ℝ)/c)^(2*l) = (j : ℝ)^(2*l) := by
  exact TreeContour.scale j l c hc

theorem coefficient (n m j l : ℕ) (d c : ℝ) (hc : 0 < c) :
    pairs m / Nat.factorial n * weight n m j l d *
      (dilate j l c * (2 * (l : ℝ)/c)^(2*l) / Nat.factorial (2*l)) =
      d * (j : ℝ)^(2*l) / (2^l * Nat.factorial l * Nat.factorial j) := by
  exact TreeContour.coefficient n m j l d c hc

theorem height_pos (j : ℕ) : 0 < height j := by
  exact TreeContour.height_pos j

theorem decrease (j : ℕ) : height (j+1) < height j := by
  exact TreeContour.decrease j

theorem peak (m l : ℕ) (h : l ≤ m) : 0 < height (2*m) / height (2*l) ∧
    height (2*m) / height (2*l) ≤ 1 := by
  exact TreeContour.peak m l h

theorem slope (c x : ℝ) (hc : 0 < c) (hx : x < 1) (hy : 2*x < c) :
    HasDerivAt (entropy c)
      (1 + Real.log ((c-2*x)/(1-x)) - (c-2*x)/(1-x)) x := by
  exact TreeContour.slope c x hc hx hy

theorem decay (c x : ℝ) (hc : 0 < c) (hx : x < 1) (hy : 2*x < c) :
    deriv (entropy c) x ≤ 0 ∧
      ((c-2*x) ≠ 1-x → deriv (entropy c) x < 0) := by
  exact TreeContour.decay c x hc hx hy

theorem linearTerm (c k : ℝ) :
    (2-c/2)*k^2 - (1+2/c)*(k*(k-1)/2) = alpha c*k^2 + beta c false*k := by
  exact TreeContour.linearTerm c k

theorem simplicity (c k : ℝ) :
    beta c false*k + (-1/2-c/2)*(c-2)*k = beta c true*k := by
  exact TreeContour.simplicity c k

theorem nonzero (c : ℝ) (simple : Bool) (hc : 1 < c) :
    alpha c ≠ 0 ∨ beta c simple ≠ 0 := by
  exact TreeContour.nonzero c simple hc

theorem support (c : ℝ) (simple : Bool) (a b y u v : ℝ) (hc : 1 < c)
    (hu : y ≠ u) (hv : y ≠ v) (huv : u ≠ v) :
    correction c simple a b y ≠ 0 ∨ correction c simple a b u ≠ 0 ∨
      correction c simple a b v ≠ 0 := by
  exact TreeContour.support c simple a b y u v hc hu hv huv

theorem phaseSlope (c x : ℝ) (hx : 0 < x) (hy : x < 2) :
    HasDerivAt (phase c) (-(x-1)*(x-c)/(x*(2-x))) x := by
  exact TreeContour.phaseSlope c x hx hy

theorem wrongSign (c x : ℝ) (hx : 1 < x) (hy : x < 2) :
    (x < c → 0 < deriv (phase c) x) ∧ (c < x → deriv (phase c) x < 0) := by
  exact TreeContour.wrongSign c x hx hy

end TreeContourChallenge
