module

public import ReceiverTest.ScoreBlocks
public import ReceiverTest.CharTaylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Score

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

def wave (t x : ℝ) := Complex.exp (((t*x:ℝ):ℂ)*Complex.I)

lemma norm_wave (t x : ℝ) : ‖wave t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma measurable_wave (t : ℝ) : Measurable (wave t) := by unfold wave; fun_prop

lemma wave_add (t x y : ℝ) : wave t (x+y) = wave t x * wave t y := by
  simp only [wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma wave_norm_sub (t x y : ℝ) : ‖wave t x - wave t y‖ ≤ |t| * |x-y| := by
  have he : wave t x - wave t y = (wave t (x-y) - 1) * wave t y := by
    rw [sub_mul, one_mul, ← wave_add, sub_add_cancel]
  rw [he, norm_mul, norm_wave, mul_one, wave, mul_comm _ Complex.I, ← abs_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma wave_integrable [IsFiniteMeasure μ] (t : ℝ) {X : Ω → ℝ} (hm : Measurable X) :
    Integrable (fun z => wave t (X z)) μ :=
  Integrable.of_bound ((measurable_wave t).comp hm).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => (norm_wave _ _).le)

lemma char_scaled (μ : Measure Ω) (t a r : ℝ) {X : Ω → ℝ} (hm : Measurable X) :
    charFun ((μ.map X).map (fun z => (z-a)/r)) t =
      wave (t/r) (-a) * ∫ z, wave (t/r) (X z) ∂μ := by
  rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    integral_map hm.aemeasurable (by fun_prop), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← wave_add, wave]
  push_cast
  congr 1
  ring

private def polynomial (t x : ℝ) : ℂ :=
  1 + ((t:ℂ)*Complex.I)*(x:ℂ) - ((t:ℂ)^2/2)*((x^2:ℝ):ℂ)

private lemma wave_remainder (t x : ℝ) :
    ‖wave t x - polynomial t x‖ ≤ 4*|t|^3*(x^2+x^4) := by
  have he : polynomial t x =
      1 + (((t*x:ℝ):ℂ))*Complex.I - (((t*x:ℝ):ℂ))^2/2 := by
    unfold polynomial
    push_cast
    ring
  rw [he]
  apply (cubic_exp (t*x)).trans
  have hx : |x|^3 ≤ x^2+x^4 := by
    have h : |x|^3 ≤ |x|^2+|x|^4 := by
      nlinarith only [sq_nonneg (|x|^2 - |x|), sq_nonneg |x|, sq_nonneg (|x|^2)]
    simpa only [show (4:ℕ)=2*2 by decide, pow_mul, sq_abs] using h
  rw [abs_mul, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

variable [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {v a : ℝ}

private lemma integral_polynomial (h : Moments μ X v a) (t : ℝ) :
    Integrable (fun z => polynomial t (X z)) μ ∧
    (∫ z, polynomial t (X z) ∂μ) = 1 - ((t:ℂ)^2/2)*(v:ℂ) := by
  have hi : Integrable (fun z => (X z : ℂ)) μ := (h.memLp.integrable (by norm_num)).ofReal (𝕜 := ℂ)
  have hj : Integrable (fun z => ((X z ^ 2 : ℝ):ℂ)) μ :=
    (h.int_pow (k := 2) (by decide) (by decide)).ofReal (𝕜 := ℂ)
  have hu := (integrable_const (1:ℂ)).fun_add (hi.const_mul ((t:ℂ)*Complex.I))
  have hv := hj.const_mul ((t:ℂ)^2/2)
  refine ⟨hu.sub' hv, ?_⟩
  unfold polynomial
  rw [integral_sub hu hv, integral_add (integrable_const _) (hi.const_mul _),
    integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    h.mean, h.second]
  simp

lemma wave_approx (h : Moments μ X v a) (t : ℝ) :
    ‖(∫ z, wave t (X z) ∂μ) - (1 - ((t:ℂ)^2/2)*(v:ℂ))‖ ≤ 4*|t|^3*(v+a) := by
  obtain ⟨hi,he⟩ := integral_polynomial h t
  have h₂ := h.int_pow (k := 2) (by decide) (by decide)
  have h₄ := h.int_pow (k := 4) (by decide) (by decide)
  rw [← he, ← integral_sub (wave_integrable t h.measurable) hi]
  apply (norm_integral_le_of_norm_le ((h₂.fun_add h₄).const_mul (4*|t|^3))
    (Eventually.of_forall fun _ => wave_remainder _ _)).trans
  rw [integral_const_mul, integral_add h₂ h₄, h.second]
  exact mul_le_mul_of_nonneg_left (add_le_add_right h.fourth _) (by positivity)

lemma wave_match (hx : Moments μ X v a) (hy : Moments μ Y v a) (t : ℝ) :
    ‖(∫ z, wave t (X z) ∂μ) - ∫ z, wave t (Y z) ∂μ‖ ≤ 8*|t|^3*(v+a) := by
  have h := norm_sub_le_of_le (wave_approx hx t) (wave_approx hy t)
  rw [sub_sub_sub_cancel_right] at h
  linarith

end Score
end ReceiverTest
