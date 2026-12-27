module

public import ShiftGap.Average

@[expose] public section
open MeasureTheory
open scoped Classical
noncomputable section

namespace ShiftGap

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

def proj (x y : ℝ) := (1 + x*y)^2 / (1 + x^2)

theorem proj_bound (x y : ℝ) : ‖proj x y‖ ≤ 1 + y^2 := by
  unfold proj
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x-y)]

theorem int_proj (h : Normalized μ) :
    Integrable (fun z : ℝ × ℝ => proj z.1 z.2) (μ.prod μ) ∧
      Integrable (fun z : ℝ × ℝ => proj z.2 z.1) (μ.prod μ) := by
  have j := (integrable_const (μ := μ) (1:ℝ)).fun_add h.second
  constructor
  · apply (j.comp_snd μ).mono'
    · apply Continuous.aestronglyMeasurable
      unfold proj
      fun_prop (disch := intros; positivity)
    · exact Filter.Eventually.of_forall fun z => proj_bound _ _
  · apply (j.comp_fst μ).mono'
    · apply Continuous.aestronglyMeasurable
      unfold proj
      fun_prop (disch := intros; positivity)
    · exact Filter.Eventually.of_forall fun z => proj_bound _ _

theorem eval_proj (h : Normalized μ) (x : ℝ) : (∫ y, proj x y ∂μ) = 1 := by
  simp_rw [proj, show ∀ y : ℝ, (1+x*y)^2 = 1 + y*(2*x) + y^2*x^2 from fun y => by ring]
  rw [integral_div, integral_add ((integrable_const _).fun_add (h.first.mul_const _))
    (h.second.mul_const _), integral_add (integrable_const _) (h.first.mul_const _),
    integral_mul_const, integral_mul_const, h.mean, h.moment]
  simpa using div_self (show (1+x^2) ≠ 0 by positivity)

/-- The squared mean radius is bounded by one plus the mean absolute difference. See `thm:length`. -/
theorem length_spread {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Normalized μ) :
    lengthMean μ ^ 2 ≤ 1 + spread μ := by
  obtain ⟨i,j⟩ := int_proj h
  have main : ∀ x y : ℝ, radius x * radius y ≤ |x-y| + (proj x y + proj y x)/2 := by
    intro x y
    unfold proj
    rw [mul_comm y x]
    exact chord _ _
  have a := integral_mono ((int_radius h).mul_prod (int_radius h))
    ((int_spread h).fun_add ((i.fun_add j).div_const 2)) (fun z => main z.1 z.2)
  rw [integral_prod_mul, integral_add (int_spread h) ((i.fun_add j).div_const 2),
    integral_div, integral_add i j, integral_prod _ i, integral_prod_symm _ j] at a
  simp only [eval_proj h, integral_const, probReal_univ, one_smul] at a
  unfold lengthMean spread
  linarith only [a]

end ShiftGap
