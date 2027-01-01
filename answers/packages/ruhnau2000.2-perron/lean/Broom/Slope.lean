module

public import Broom.Costs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Broom

variable {V : Type} [Fintype V]

/-- The missing tail dominates the possible negative derivative at a feasible root.
See `lem:slope`. -/
theorem slope (q z l v : ℝ) (hq : 0 < q) (hu : q ≤ 51/100)
    (hz : 0 < z) (hb : z ≤ q^2) (hl : 3 ≤ l)
    (hroot : 2*q-1 ≤ z^2*q^2)
    (hv : l*z*q^2 - (2*q-1)/(1-q)^2 ≤ (1-q^2)*v) : 0 < v := by
  have q1 : 0 < 1-q := by linarith
  have wu : 0 < 1-q^2 := by nlinarith
  have e : z < l*(1-q)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (1-q))]
  have j : (2*q-1)/(1-q)^2 < l*z*q^2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    exact lt_of_le_of_lt hroot (by
      linarith [mul_lt_mul_of_pos_right e (show 0 < z*q^2 by positivity)])
  by_contra! bad
  linarith [mul_nonpos_of_nonneg_of_nonpos wu.le bad]

/-- Exact gap of the infinite path profile above its minimum. See `lem:limit`. -/
theorem limitCost (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    1 + (q + 1/q) + q^2/(1-q) = 4 + (2*q-1)^2/(q*(1-q)) := by
  have : 0 < 1-q := by linarith
  field_simp
  ring

end Broom
