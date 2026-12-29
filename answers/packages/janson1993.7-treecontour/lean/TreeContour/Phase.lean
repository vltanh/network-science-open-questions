module

public import TreeContour.Profiles

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeContour



/-- The phase derivative factors at both stationary points. See `lem:phase`. -/
theorem phaseSlope (c x : ℝ) (hx : 0 < x) (hy : x < 2) :
    HasDerivAt (phase c) (-(x-1)*(x-c)/(x*(2-x))) x := by
  have d := hasDerivAt_id' x
  unfold phase
  convert (((d.sub_const 1).sub ((d.log hx.ne').const_mul (c/2))).add
    (((d.const_sub 2).log (sub_pos.mpr hy).ne').const_mul (1-c/2))) using 1
  have h : 0 < 2-x := by linarith
  field_simp
  ring

/-- The real phase rises to the saddle and then falls. See `lem:sign`. -/
theorem wrongSign (c x : ℝ) (hx : 1 < x) (hy : x < 2) :
    (x < c → 0 < deriv (phase c) x) ∧ (c < x → deriv (phase c) x < 0) := by
  rw [(phaseSlope c x (by linarith) hy).deriv]
  have hd : 0 < x*(2-x) := mul_pos (by linarith) (by linarith)
  constructor
  · intro h
    exact div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) hd
  intro h
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hd

end TreeContour
