module

public import DisjointDensity.RoundingDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensityChallenge

open DisjointDensity

/-- The hyperplane estimate for the contribution of one eligible arc. See `eq:angle`. -/
theorem angle (z b ρ : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hρ : ρ ≤ 1) (hmin : -(1 - z) ≤ ρ) (hjoint : b - 3/2 * (1-z) ≤ ρ) :
    z * (1/2 + b / Real.pi) ≤ hemisphere ρ := by sorry

/-- Piecewise evaluation of the integrated lower bound for an arc. See `eq:profile`. -/
theorem curve (c R : ℝ) (hc : 0 < c) (hR : 1 ≤ R) :
    let m := min (R / c) c
    scoreCurve c R = m/2 + 7*m/(44*(c+1/c)*R) * max 0 (m - (R-1)/c) := by sorry

/-- Exact lower bound for the bias distribution. See `lem:certificate`. -/
theorem certificate (R : ℝ) (hR : 1 ≤ R) : 51001/100000 ≤ mixture R := by sorry

end DisjointDensityChallenge
