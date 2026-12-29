module

public import DisjointDensity.RoundingDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensityChallenge

open DisjointDensity

/-- An individual normalized level in the semidefinite rounding rule. See `lem:oneLevel`. -/
theorem oneLevel (c R z r t ρ : ℝ) (hc : 0 < c) (hR : 1 ≤ R)
    (hz : 0 ≤ z) (hz' : z ≤ 1) (hr : 0 ≤ r) (hm : r ≤ min (R/c) c)
    (ht : 0 ≤ t) (ht' : c*t ≤ 1) (hρ : ρ ≤ 1)
    (hl : z*r/R - min (r/R) (t*(1-z/R)) - c*(1-z) ≤ (c+1/c)*ρ) :
    z * (1/2 + (r/R - min (r/R) (t*(1-1/R))) / (c+1/c) / Real.pi) ≤ hemisphere ρ := by sorry

/-- Midpoint quadrature for one arc, with its eligibility and conflict thresholds.
See `thm:arcScore`. -/
theorem arcScore (I : Type) [Fintype I] (c R z ν l : ℝ)
    (hc : 0 < c) (hR : 1 ≤ R) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hν : 0 ≤ ν) (hl : 0 ≤ l) (hl' : l ≤ min (R/c) c) (hcl : c*ν*l ≤ 1)
    (r w ρ : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, 0 ≤ r i)
    (hm : ∀ i, r i ≤ min (R/c) c) (hρ : ∀ i, ρ i ≤ 1)
    (hcor : ∀ i, z*r i/R - min (r i/R) ((if r i ≤ l then ν*r i else 0) * (1-z/R)) -
      c*(1-z) ≤ (c+1/c)*ρ i)
    (hmass : ∑ i, w i = min (R/c) c)
    (hfirst : ∑ i, w i*r i = (min (R/c) c)^2/2)
    (hpart : ∑ i, w i * (if r i ≤ l then r i else 0) = l^2/2) :
    z * scoreCurve c R ≤ ∑ i, w i * hemisphere (ρ i) := by sorry

end DisjointDensityChallenge
