module

public import ShiftGap.Defs

@[expose] public section
open MeasureTheory
open scoped Classical
noncomputable section

namespace ShiftGap

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem rad_sq (x : ℝ) : radius x ^ 2 = 1 + x ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem rad_pos (x : ℝ) : 0 < radius x := by
  unfold radius
  positivity

theorem rad_neg (x : ℝ) : radius (-x) = radius x := by simp [radius]

theorem sorted_three (x y z : ℝ) (a : x ≤ y) (b : y ≤ z) :
    (x-y)^2 + (y-z)^2 + (z-x)^2 ≤
      |(y-x)^2 - (z-x)^2| + |(x-y)^2 - (z-y)^2| + |(x-z)^2 - (y-z)^2| := by
  have h := neg_le_abs ((y-x)^2 - (z-x)^2)
  have k := le_abs_self ((x-z)^2 - (y-z)^2)
  rcases le_total (y-x) (z-y) with t | t
  · linarith only [h, k, neg_le_abs ((x-y)^2 - (z-y)^2),
      mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr t)]
  · linarith only [h, k, le_abs_self ((x-y)^2 - (z-y)^2),
      mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr t)]

/-- The anchored costs dominate half the sum of the squared distances. See `lem:line`. -/
theorem line_three (x y z : ℝ) :
    ((x-y)^2 + (y-z)^2 + (z-x)^2) / 2 ≤
      kernel (-x) y z + kernel (-y) x z + kernel (-z) x y := by
  simp only [kernel, ← sub_eq_add_neg]
  rcases le_total x y with a|a
  · rcases le_total y z with b|b
    · have t := sorted_three x y z a b
      linarith only [t]
    · rcases le_total x z with d|d
      · have t := sorted_three x z y d b
        simp only [abs_sub_comm] at t
        linarith only [t]
      · have t := sorted_three z x y d a
        simp only [abs_sub_comm] at t
        linarith only [t]
  · rcases le_total x z with b|b
    · have t := sorted_three y x z a b
      simp only [abs_sub_comm] at t
      linarith only [t]
    · rcases le_total y z with d|d
      · have t := sorted_three y z x d b
        simp only [abs_sub_comm] at t
        linarith only [t]
      · have t := sorted_three z y x d a
        simp only [abs_sub_comm] at t
        linarith only [t]

/-- The defect in the planar determinant bound is controlled by a pair of projections. See `lem:chord`. -/
theorem chord (x y : ℝ) :
    radius x * radius y ≤ |x-y| +
      ((1 + x*y)^2 / (1 + x^2) + (1 + x*y)^2 / (1 + y^2)) / 2 := by
  have a := rad_pos x
  have b := rad_pos y
  have ident : (radius x * radius y)^2 = |x-y|^2 + (1+x*y)^2 := by
    rw [mul_pow, rad_sq, rad_sq, sq_abs]
    ring
  have le : |x-y| ≤ radius x * radius y :=
    le_of_sq_le_sq (by rw [ident]; exact le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  calc
    _ ≤ |x-y| + (1+x*y)^2 / (radius x * radius y) := by
      rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      nlinarith only [ident, mul_le_mul_of_nonneg_left le (abs_nonneg (x-y))]
    _ ≤ _ := by
      rw [← rad_sq x, ← rad_sq y]
      apply add_le_add le_rfl
      field_simp
      nlinarith only [mul_nonneg (sq_nonneg (1+x*y)) (sq_nonneg (radius x - radius y))]

end ShiftGap
