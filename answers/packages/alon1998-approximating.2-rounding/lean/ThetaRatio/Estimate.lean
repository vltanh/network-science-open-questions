module

public import ThetaRatio.Sampling

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaRatio



/-- The threshold estimate absorbs the logarithmic tail loss. See `lem:tail`. -/
theorem penaltyBound (F H T Z q y r : ℝ) (hq : 3 ≤ q) (hy : y ≤ q)
    (ht : T ≤ H) (hz : Z ≤ H - T + 2 * q)
    (h : 2 * F ≤ (q - 2) * r + 2 * (T + y + 4 * q) + Z + 12) :
    2 * F ≤ (q - 2) * r + 2 * H + 16 * q := by
  linarith

/-- A finite rounding law bounds the order by the degree scale. See `lem:step`. -/
theorem roundStep (q F B H : ℝ) (hq : 3 ≤ q)
    (w : RoundLaw q F B H) :
    q * F ≤ (q - 2) * B + q * (H + 28) := by
  have h := (edgeMass w.p w.s w.e _ (Real.exp_pos _).le w.mass w.norm w.size
    w.edges w.density).trans w.upper
  have hp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mp h)
    (show 0 ≤ q - 2 by linarith)
  linarith [w.tail]

end ThetaRatio
