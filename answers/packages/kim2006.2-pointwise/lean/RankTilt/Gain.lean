module

public import RankTilt.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace RankTilt

private theorem logTangent {x z : ℝ} (hx : x < 1) (hz : z < 1) :
    (1 / (1-z)) * (x-z) ≤ -Real.log (1-x) - -Real.log (1-z) := by
  have hp := sub_pos.mpr hx
  have hq := sub_pos.mpr hz
  have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at h
  have e : (1-x) / (1-z) - 1 = -(1 / (1-z)) * (x-z) := by
    field_simp
    ring
  rw [e] at h
  linarith

private theorem gap (x : ℝ) : 1/4 ≤ 1 - min x (3/4) := by
  linarith [min_le_right x (3/4)]

theorem gainSlope_le (x : ℝ) : gainSlope x ≤ 4 := by
  have h := gap x
  unfold gainSlope
  rw [div_le_iff₀ (by linarith)]
  linarith

private theorem slopeDiff {x z : ℝ} (h : z ≤ x) :
    gainSlope x - gainSlope z ≤ 16 * (x-z) := by
  have hx := gap x
  have hz := gap z
  have hp : 0 < 1 - min x (3/4) := by linarith
  have hq : 0 < 1 - min z (3/4) := by linarith
  have hm : min x (3/4) - min z (3/4) ≤ x-z := by
    rcases le_total z (3/4) with ht | ht
    · rw [min_eq_left ht]
      linarith [min_le_left x (3/4)]
    · rw [min_eq_right ht, min_eq_right (ht.trans h)]
      linarith
  have he : gainSlope x - gainSlope z =
      (min x (3/4) - min z (3/4)) / ((1-min x (3/4))*(1-min z (3/4))) := by
    unfold gainSlope
    field_simp
    ring
  rw [he, div_le_iff₀ (mul_pos hp hq)]
  refine hm.trans ?_
  have hb : (1/4:ℝ) * (1/4) ≤ (1-min x (3/4))*(1-min z (3/4)) :=
    mul_le_mul hx hz (by norm_num) hp.le
  linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h)]

private theorem gainLinear (x : ℝ) :
    gain x = -Real.log (1 - min x (3/4)) + gainSlope x * (x-min x (3/4)) := by
  unfold gain gainSlope
  split
  · next h => simp [min_eq_left h]
  · next h => norm_num [min_eq_right (le_of_not_ge h)]

theorem gainTangent (x z : ℝ) : gainSlope z * (x-z) ≤ gain x - gain z := by
  have hx : min x (3/4) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hz : min z (3/4) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h := logTangent hx hz
  change gainSlope z * (min x (3/4) - min z (3/4)) ≤ _ at h
  have he : gainSlope z * (x - min x (3/4)) ≤ gainSlope x * (x - min x (3/4)) := by
    rcases le_total x (3/4) with hx' | hx'
    · simp [min_eq_left hx']
    · have h4 : gainSlope x = 4 := by norm_num [gainSlope, min_eq_right hx']
      rw [h4, min_eq_right hx']
      exact mul_le_mul_of_nonneg_right (gainSlope_le z) (sub_nonneg.mpr hx')
  rw [gainLinear x, gainLinear z]
  linarith

/-- The truncated gain is a bounded minorant on the admissible interval. -/
theorem gainBounds (x : ℝ) (h : 0 ≤ x) (hx : x < 1) :
    0 ≤ gain x ∧ gain x ≤ -Real.log (1-x) ∧ gain x ≤ 4*x := by
  have h₀ : gain 0 = 0 := by norm_num [gain]
  have h₁ : gainSlope 0 = 1 := by norm_num [gainSlope]
  have hlo := gainTangent x 0
  have hhi := gainTangent 0 x
  rw [h₀, h₁] at hlo
  rw [h₀] at hhi
  refine ⟨by linarith, ?_, by linarith [mul_le_mul_of_nonneg_right (gainSlope_le x) h]⟩
  unfold gain
  split
  · exact le_rfl
  · have hb := logTangent hx (show (3:ℝ)/4 < 1 by norm_num)
    norm_num at hb ⊢
    linarith

/-- Global one-sided quadratic remainders, including across the point of truncation. -/
theorem gainRemainder (x z : ℝ) :
    0 ≤ gain x - gain z - gainSlope z * (x-z) ∧
      gain x - gain z - gainSlope z * (x-z) ≤ 16 * (x-z)^2 := by
  refine ⟨sub_nonneg.mpr (gainTangent x z), ?_⟩
  have h := gainTangent z x
  rcases le_total z x with hzx | hzx
  · linarith [mul_le_mul_of_nonneg_right (slopeDiff hzx) (sub_nonneg.mpr hzx)]
  · linarith [mul_le_mul_of_nonneg_right (slopeDiff hzx) (sub_nonneg.mpr hzx)]

theorem gainDifference (x y : ℝ) : |gain x - gain y| ≤ 4 * |x-y| := by
  have h (s t : ℝ) : gain s - gain t ≤ 4 * |s-t| := by
    have hp : 0 ≤ gainSlope s := by unfold gainSlope; exact one_div_nonneg.mpr (by linarith [gap s])
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (s-t)) hp
    have h₂ := mul_le_mul_of_nonneg_right (gainSlope_le s) (abs_nonneg (s-t))
    linarith [gainTangent t s]
  exact abs_sub_le_iff.mpr ⟨h x y, by rw [abs_sub_comm x y]; exact h y x⟩

private theorem slopeAtZero {x : ℝ} (hx : 0 ≤ x) : |gainSlope x - 1| ≤ 4*x := by
  have h := gap x
  have hp := min_le_left x (3/4)
  have hn : 0 ≤ min x (3/4) := le_min hx (by norm_num)
  unfold gainSlope
  rw [abs_le, le_sub_iff_add_le, le_div_iff₀ (by linarith), sub_le_iff_le_add,
    div_le_iff₀ (by linarith)]
  constructor <;> nlinarith

/-- Only the mixed variation survives to first order under a pair of swaps. -/
theorem gainMixed (x y z w R : ℝ) (hx : 0 ≤ x)
    (hy : |y-x| ≤ R) (hz : |z-x| ≤ R) (hw : |w-x| ≤ R) :
    |gain x - gain y - gain z + gain w - (x-y-z+w)| ≤
      4*x*|x-y-z+w| + 48*R^2 := by
  have rem (a : ℝ) (ha : |a-x| ≤ R) :
      0 ≤ gain a - gain x - gainSlope x * (a-x) ∧
        gain a - gain x - gainSlope x * (a-x) ≤ 16*R^2 := by
    obtain ⟨h₁,h₂⟩ := gainRemainder a x
    refine ⟨h₁,h₂.trans ?_⟩
    rw [← sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha _) (by norm_num)
  obtain ⟨hy₁,hy₂⟩ := rem y hy
  obtain ⟨hz₁,hz₂⟩ := rem z hz
  obtain ⟨hw₁,hw₂⟩ := rem w hw
  have hlin : |(gainSlope x-1)*(x-y-z+w)| ≤ 4*x*|x-y-z+w| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (slopeAtZero hx) (abs_nonneg _)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hlin
  exact abs_le.mpr ⟨by linarith [sq_nonneg R], by linarith [sq_nonneg R]⟩

end RankTilt
