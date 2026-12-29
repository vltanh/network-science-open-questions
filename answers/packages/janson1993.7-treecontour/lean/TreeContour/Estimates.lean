module

public import TreeContour.Lift

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeContour



/-- The derivative of the exponential rate depends on the residual density. See `lem:slope`. -/
theorem slope (c x : ℝ) (hc : 0 < c) (hx : x < 1) (hy : 2*x < c) :
    HasDerivAt (entropy c)
      (1 + Real.log ((c-2*x)/(1-x)) - (c-2*x)/(1-x)) x := by
  have hp : 0 < 1-x := by linarith
  have hm : 0 < c-2*x := by linarith
  have hq : 0 < 1-2*x/c := by rw [sub_pos, div_lt_iff₀ hc]; linarith
  have d := hasDerivAt_id' x
  have u := d.const_sub 1
  have v := ((d.const_mul 2).div_const c).const_sub 1
  unfold entropy
  convert (((((d.mul_const (1 + Real.log c)).add
    (((d.const_mul 2).const_sub c).mul (u.log hp.ne'))).sub
    (u.mul (u.log hp.ne'))).sub d).sub
    ((d.const_sub (c/2)).mul (v.log hq.ne'))).sub d using 1
  rw [Real.log_div hm.ne' hp.ne',
    show 1-2*x/c = (c-2*x)/c by field_simp,
    Real.log_div hm.ne' hc.ne']
  field_simp
  ring

/-- The rate decreases strictly off residual density one. See `lem:decay`. -/
theorem decay (c x : ℝ) (hc : 0 < c) (hx : x < 1) (hy : 2*x < c) :
    deriv (entropy c) x ≤ 0 ∧
      ((c-2*x) ≠ 1-x → deriv (entropy c) x < 0) := by
  have h : 0 < (c-2*x)/(1-x) := div_pos (by linarith) (by linarith)
  rw [(slope c x hc hx hy).deriv]
  constructor
  · linarith [Real.log_le_sub_one_of_pos h]
  intro hne
  have he : (c-2*x)/(1-x) ≠ 1 := by
    rw [ne_eq, div_eq_one_iff_eq (by linarith : (1-x) ≠ 0)]
    exact hne
  linarith [Real.log_lt_sub_one_of_pos h he]

end TreeContour
