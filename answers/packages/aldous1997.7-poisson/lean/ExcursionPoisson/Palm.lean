module

public import ExcursionPoisson.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ExcursionPoisson



/-- A shift absorbs a removed length. See `lem:deletion`. -/
theorem deletion (r x y : ℝ) :
    weight r (x + y) = weight r x + weight (r+x) y := by
  unfold weight
  ring

/-- The two-point weight factors into marginal and interaction terms. See `lem:pair`. -/
theorem pair (r x y : ℝ) :
    Real.exp (-weight r (x+y)) =
      Real.exp (-weight r x) * Real.exp (-weight r y) *
        Real.exp (-(x*y*(r+(x+y)/2))) := by
  rw [← Real.exp_add, ← Real.exp_add, deletion]
  congr 1
  unfold weight
  ring

/-- The parameter derivative multiplies by the negative rate. See `lem:derivative`. -/
theorem derivative (r s : ℝ) :
    HasDerivAt (fun u => Real.exp (-weight u s))
      (-rate r s * Real.exp (-weight r s)) r := by
  have hi := hasDerivAt_id' r
  have hw : HasDerivAt (fun u : ℝ => -weight u s) (-rate r s) r := by
    have h := (((((hi.mul hi).mul_const s).div_const 2).add
      ((hi.mul_const (s^2)).div_const 2)).add_const (s^3 / 6)).neg
    unfold weight rate
    simp_rw [pow_two] at h ⊢
    convert h using 1
    ring
  simpa only [mul_comm] using hw.exp

end ExcursionPoisson
