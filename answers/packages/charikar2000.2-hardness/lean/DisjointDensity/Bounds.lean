module

public import DisjointDensity.KernelDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensity

/-- The endpoint of the admissible interval for the matching weight. See `lem:coefficient`. -/
theorem coefficient (μ : ℝ) : Calibration μ ↔ coeff ≤ μ := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 10 by norm_num)
  have hr : (3:ℝ) ≤ Real.sqrt 10 := by nlinarith [Real.sqrt_nonneg 10]
  unfold Calibration coeff
  constructor
  · rintro ⟨hp, hq⟩
    have : Real.sqrt 10 ≤ 4 * μ + 3 := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [hs]
      nlinarith
    linarith
  · intro h
    have h₁ : Real.sqrt 10 ≤ 4 * μ + 3 := by linarith
    refine ⟨by linarith, ?_⟩
    nlinarith [pow_le_pow_left₀ (Real.sqrt_nonneg 10) h₁ 2]

/-- The scalar comparison for a pair of unequal or incomplete sides. See `lem:calibration`. -/
theorem calibration (s t e n μ : ℝ) (hs : 0 ≤ s) (hst : s ≤ t)
    (hn : s + t ≤ n) (he : e ≤ s) (hμ : Calibration μ) :
    n * e + s * t + n * μ * s ≤
      (2 * e + (n - s - t) / 2 + n * (1 / 2 + μ)) * Real.sqrt (s * t) := by
  let b := Real.sqrt (s * t)
  have ht : 0 ≤ t := hs.trans hst
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 = s * t := Real.sq_sqrt (by positivity)
  have hbs : s ≤ b := le_of_sq_le_sq (by nlinarith) hb
  have hbn : 2 * b ≤ n := by nlinarith [sq_nonneg (s - t)]
  obtain ⟨hμ, hdisc⟩ := hμ
  have hq : 3 * b ≤ 2 * ((1 + μ) * s + (1 / 2 + μ) * t) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, hb2]
    linarith only [sq_nonneg ((1 + μ) * s - (1 / 2 + μ) * t),
      mul_le_mul_of_nonneg_right hdisc (mul_nonneg hs ht)]
  have hgap : 0 ≤ (b - s) * ((1 + μ) * (n - (s + t)) +
      ((1 + μ) * s + (1 / 2 + μ) * t - 3 / 2 * b)) :=
    mul_nonneg (sub_nonneg.mpr hbs)
      (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hn)) (by linarith only [hq]))
  change _ ≤ _ * b
  linarith only [hgap, hb2, mul_nonneg (sub_nonneg.mpr hbn) (sub_nonneg.mpr he)]

end DisjointDensity
