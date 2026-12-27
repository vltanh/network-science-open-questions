module

public import ShiftGap.Pointwise

@[expose] public section
open MeasureTheory
open scoped Classical
noncomputable section

namespace ShiftGap

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem int_radius (h : Normalized μ) : Integrable radius μ := by
  apply ((integrable_const (μ := μ) (1:ℝ)).fun_add h.second).mono'
  · exact (show Continuous radius by unfold radius; fun_prop).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (rad_pos x)]
    nlinarith [rad_sq x, sq_nonneg (x^2)]

theorem int_spread (h : Normalized μ) :
    Integrable (fun z : ℝ × ℝ => |z.1 - z.2|) (μ.prod μ) :=
  ((h.first.comp_fst μ).sub' (h.first.comp_snd μ)).abs

theorem int_square (h : Normalized μ) (c : ℝ) :
    Integrable (fun x => (x + c)^2) μ := by
  convert (h.second.fun_add (h.first.mul_const (2*c))).fun_add (integrable_const (μ := μ) (c^2)) using 1
  ext x
  ring

theorem int_kernel (h : Normalized μ) (c : ℝ) :
    Integrable (fun z : ℝ × ℝ => kernel c z.1 z.2) (μ.prod μ) :=
  ((((int_square h c).comp_fst μ).sub' ((int_square h c).comp_snd μ)).abs).div_const _

theorem moment_square (h : Normalized μ) (c : ℝ) :
    (∫ x, (x + c)^2 ∂μ) = 1 + c^2 := by
  simp_rw [show ∀ x : ℝ, (x+c)^2 = x^2 + x*(2*c) + c^2 from fun x => by ring]
  rw [integral_add (h.second.fun_add (h.first.mul_const (2*c))) (integrable_const _),
    integral_add h.second (h.first.mul_const _), integral_mul_const, h.mean, h.moment]
  simp

theorem int_pair_square (h : Normalized μ) :
    Integrable (fun z : ℝ × ℝ => (z.1 - z.2)^2) (μ.prod μ) := by
  convert ((h.second.comp_fst μ).sub' ((h.first.mul_prod h.first).mul_const 2)).fun_add
    (h.second.comp_snd μ) using 1
  ext x
  ring

theorem moment_pair (h : Normalized μ) :
    (∫ z : ℝ × ℝ, (z.1-z.2)^2 ∂μ.prod μ) = 2 := by
  rw [integral_prod _ (int_pair_square h)]
  simp_rw [show ∀ x y : ℝ, (x-y)^2 = (y + -x)^2 from fun x y => by ring,
    moment_square h, neg_sq]
  rw [integral_add (integrable_const _) h.second, h.moment]
  norm_num

end ShiftGap
