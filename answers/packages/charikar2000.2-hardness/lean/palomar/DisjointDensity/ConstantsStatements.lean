module

public import DisjointDensity.ParityDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensityChallenge

open DisjointDensity

/-- Below the matching threshold a triangle profile beats the balanced score.
See `lem:triangle`. -/
theorem triangle (μ : ℝ) (hμ : μ < coeff) :
    ∃ t : ℝ, 1 < t ∧ t < 2 ∧
      (2/(1+t) + 1/2 + μ) * Real.sqrt t < 1 + t/(1+t) + μ := by sorry

/-- Optimal local cut values of the parity gadgets. See `lem:parity`. -/
theorem parity (r a b c : Bool) :
    parityCost r a b c = 14 + (if r then 2 else 0) +
      (if (a ^^ b ^^ c) = r then 2 else 0) := by sorry

/-- The limiting ratios and the expansion bound. See `lem:ratios`. -/
theorem ratios :
    let offset := 1/2 + coeff
    (16/21 + offset)/(17/21 + offset) =
      (43 + 21*Real.sqrt 10)/(47 + 21*Real.sqrt 10) ∧
    (16/21 + offset)/(17/21 + offset) < 219/227 ∧
    (3/4 + offset)/((1+1/Real.sqrt 2)/2 + offset) < 463/500 ∧
    (1 + coeff)/(2 + coeff) < 51/100 := by sorry

end DisjointDensityChallenge
