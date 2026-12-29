module

public import QuasiScale.Contrast

public section
open Finset
open QuasiScale
open scoped Classical

namespace QuasiScaleChallenge

theorem singular :
    let z : V := (11/75-1/4, 4/75-1/4)
    let y := scale true (start z)
    pos (start z) ∧ y.1 = 11/12 ∧ y.2.1 = 1/12 ∧ y.2.2 = 7/15 ∧
      1-(y.1+y.2.1) = 0 ∧ ¬ safe true z := by
  exact QuasiScale.singular

theorem derivative (fast : Bool) :
    (∃ l : V →L[ℝ] V, HasFDerivAt (cycle fast) l 0 ∧ ∀ z, l z = linear fast z) ∧
    cycle fast 0 = 0 ∧ ∀ᶠ z in nhds (0 : V), safe fast z := by
  exact QuasiScale.derivative fast

theorem regularBound (z y : V) (h : ‖y - linear false z‖ ≤ 1/400 * ‖z‖) :
    ‖y‖ ≤ 31/40 * ‖z‖ := by
  exact QuasiScale.regularBound z y h

theorem quasiBound (z y : V) (hz : cone z) (h : ‖y - linear true z‖ ≤ 1/400 * ‖z‖) :
    cone y ∧ 39/50 * ‖z‖ ≤ ‖y‖ ∧ ‖y‖ ≤ 93/100 * ‖z‖ := by
  exact QuasiScale.quasiBound z y hz h

theorem reversal :
    ∃ r : ℝ, 0 < r ∧ ∀ z : V, cone z → ‖z‖ < r → ∀ k : ℕ,
      safe false (powers false z k) ∧ safe true (powers true z k) ∧
      ‖powers false z k‖ ≤ (31/40)^k * ‖z‖ ∧
      (39/50)^k * ‖z‖ ≤ ‖powers true z k‖ ∧
      ‖powers true z k‖ ≤ (93/100)^k * ‖z‖ := by
  exact QuasiScale.reversal

theorem slower :
    ∃ r : ℝ, 0 < r ∧ ∀ z : V, cone z → ‖z‖ < r →
      Filter.Tendsto (powers false z) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (powers true z) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k => ‖powers false z k‖ / ‖powers true z k‖)
        Filter.atTop (nhds 0) := by
  exact QuasiScale.slower

theorem residue (c a : ℝ) :
    let C := c - (7/32)*a
    let A := (11/16)*a
    C - (7/10)*A = c - (7/10)*a := by
  exact QuasiScale.residue c a

theorem drift (s z : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hz : ∀ k, 0 ≤ z k)
    (hc : ∀ k, z (k+1) ≤ 9/10 * z k)
    (hs : ∀ k, |s (k+1) - s k| ≤ K*z k) (k : ℕ) :
    |s k - s 0| ≤ 10*K*(z 0 - z k) := by
  exact QuasiScale.drift s z K hK hz hc hs k

end QuasiScaleChallenge
