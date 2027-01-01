module

public import ReceiverTest.LogError

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

lemma quadratic_bounds (y d : ℝ) (hy : 0 ≤ y) (hd : 0 < d) :
    0 ≤ D d y ∧ D d y ≤ 2*(y-d)^2/d := by
  rcases hy.eq_or_lt with rfl | hy
  · simp only [D,zero_mul,sub_zero,zero_add,zero_sub,neg_sq]
    constructor
    · positivity
    · apply le_of_eq; field_simp
  have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hd hy)) hy.le
  have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hd)) hy.le
  rw [Real.log_div hd.ne' hy.ne',mul_sub y (d/y),mul_div_cancel₀ _ hy.ne'] at a
  unfold D
  constructor
  · rw [Real.log_div hy.ne' hd.ne']
    linarith only [a]
  · calc
      _ ≤ 2 * (y * (y/d-1) - y+d) := by linarith only [b]
      _ = _ := by field_simp; ring

private lemma cubic_high (y d : ℝ) (hd : 0 < d) (h : d ≤ y) :
    |D d y - (y-d)^2/d| ≤ 2*|y-d|^3/d^2 := by
  have hy := hd.trans_le h
  let u := (y-d)/d
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr h) hd.le
  have he : 1+u = y/d := by unfold u; field_simp; ring
  have hi : D d y - (y-d)^2/d = -(2*y)*((u + u/(1+u))/2 - Real.log (1+u)) := by
    rw [he,D]
    unfold u
    field_simp
    ring
  rw [hi,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 2*y)]
  apply le_trans (mul_le_mul_of_nonneg_left (trapezoidError u hu) (by positivity))
  rw [he,abs_of_nonneg (sub_nonneg.mpr h)]
  unfold u
  field_simp
  linarith only [pow_nonneg (sub_nonneg.mpr h) 3]

private lemma cubic_low (y d : ℝ) (hd : 0 < d) (h : y ≤ d) (h' : d ≤ 2*y) :
    |D d y - (y-d)^2/d| ≤ 2*|y-d|^3/d^2 := by
  have hy : 0 < y := by linarith
  let u := (d-y)/y
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr h) hy.le
  have he : 1+u = d/y := by unfold u; field_simp; ring
  have hi : D d y - (y-d)^2/d = 2*y*((u + u/(1+u))/2 - Real.log (1+u)) := by
    rw [he,D,Real.log_div hy.ne' hd.ne',Real.log_div hd.ne' hy.ne']
    unfold u
    field_simp
    ring
  rw [hi,abs_mul,abs_of_pos (by positivity : 0 < 2*y)]
  apply le_trans (mul_le_mul_of_nonneg_left (trapezoidError u hu) (by positivity))
  rw [he,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
  unfold u
  field_simp
  linarith only [mul_le_mul_of_nonneg_right (show d ≤ 6*y by linarith)
    (pow_nonneg (sub_nonneg.mpr h) 3)]

/-- Global remainder and quadratic bounds apply to every nonnegative count. See `eq:taylor`. -/
theorem devianceTaylor (y d : ℝ) (hy : 0 ≤ y) (hd : 0 < d) :
    0 ≤ D d y ∧ D d y ≤ 2*(y-d)^2/d ∧ |D d y - (y-d)^2/d| ≤ 2*|y-d|^3/d^2 := by
  obtain ⟨hl,hu⟩ := quadratic_bounds y d hy hd
  refine ⟨hl,hu,?_⟩
  rcases le_total d y with h|h
  · exact cubic_high y d hd h
  rcases le_total d (2*y) with h'|h'
  · exact cubic_low y d hd h h'
  rw [mul_div_assoc] at hu
  calc
    _ ≤ (y-d)^2/d := by rw [abs_le]; constructor <;> linarith only [hl,hu]
    _ ≤ _ := by
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg (y-d))]

end ReceiverTest
