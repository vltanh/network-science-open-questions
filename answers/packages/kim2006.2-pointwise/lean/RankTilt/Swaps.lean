module

public import RankTilt.Weights

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

variable {V : Type}

/-- Bound an alternating exponential difference at its maximal corner. See `lem:corners`. -/
theorem corners (x y z w : ℝ) (hy : y ≤ x) (hz : z ≤ x) (hw : w ≤ x) :
    |Real.exp x - Real.exp y - Real.exp z + Real.exp w| ≤
      Real.exp x * ((x-y)*(x-z) + |x-y-z+w|) := by
  have ex := Real.exp_pos x
  have hy' : 0 ≤ Real.exp x - Real.exp y := sub_nonneg.mpr (Real.exp_le_exp.mpr hy)
  have hz' : 0 ≤ Real.exp x - Real.exp z := sub_nonneg.mpr (Real.exp_le_exp.mpr hz)
  have prod := mul_le_mul (increment x y hy) (increment x z hz) hz'
    (hy'.trans (increment x y hy))
  have eq : Real.exp (y+z-x) * Real.exp x = Real.exp y * Real.exp z := by
    rw [← Real.exp_add, sub_add_cancel, Real.exp_add]
  have ulo : 0 ≤ Real.exp x - Real.exp y - Real.exp z + Real.exp (y+z-x) := by
    apply nonneg_of_mul_nonneg_left _ ex
    nlinarith [mul_nonneg hy' hz']
  have uhi : Real.exp x - Real.exp y - Real.exp z + Real.exp (y+z-x) ≤
      Real.exp x * ((x-y)*(x-z)) := by
    apply le_of_mul_le_mul_right _ ex
    nlinarith
  have delta : |Real.exp w - Real.exp (y+z-x)| ≤ Real.exp x * |x-y-z+w| := by
    rcases le_total (y+z-x) w with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
          abs_of_nonneg (show 0 ≤ x-y-z+w by linarith)]
      have a := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hw) (sub_nonneg.mpr h)
      linarith [increment w (y+z-x) h]
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),
          abs_of_nonpos (show x-y-z+w ≤ 0 by linarith)]
      have a := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (show y+z-x ≤ x by linarith)) (sub_nonneg.mpr h)
      linarith [increment (y+z-x) w h]
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith [(abs_le.mp delta).1, ulo.trans uhi]
  · linarith [(abs_le.mp delta).2]

/-- Separate the centred factors of a triple. See `lem:centered`. -/
theorem centered (p x y z : ℝ) :
    (p+x)*(p+y)*(p+z) =
      p^3 + p^2*(x+y+z) + p*(x*y+x*z+y*z) + x*y*z := by
  ring

end RankTilt
