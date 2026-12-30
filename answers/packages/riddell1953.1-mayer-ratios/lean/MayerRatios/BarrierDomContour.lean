module

public import MayerRatios.BarrierDomFourier
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace MayerRatios.Barrier.Dominance

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {F : ℂ → ℂ} {d c C L : ℝ}

private lemma vertical {x : ℝ}
    (hc : ∀ y : ℝ, ContinuousAt F (point x y))
    (hb : ∀ y : ℝ, ‖F (point x y)‖ ≤ C/(1+y^2)) :
    Integrable (fun y : ℝ => F (point x y)) ∧
    ‖∫ y : ℝ, F (point x y)‖ ≤ C*Real.pi := by
  have hi := integrable_inv_one_add_sq.const_mul C
  have hm : ∀ᵐ y : ℝ, ‖F (point x y)‖ ≤ C*(1+y^2)⁻¹ :=
    Eventually.of_forall fun y => by rw [← div_eq_mul_inv]; exact hb y
  have h : Continuous (fun y => F (point x y)) := continuous_iff_continuousAt.mpr fun y =>
    (hc y).comp (f := point x) (by unfold point; fun_prop)
  refine ⟨hi.mono' h.aestronglyMeasurable hm,?_⟩
  have hle := norm_integral_le_of_norm_le (f := fun y => F (point x y)) hi hm
  rw [integral_const_mul,integral_univ_inv_one_add_sq] at hle
  exact hle

private lemma horizontal (hdc : d < c)
    (hb : ∀ x ∈ Set.Icc d c, ∀ y : ℝ, c ≤ |y| → ‖F (point x y)‖ ≤ C/(1+y^2)) :
    Tendsto (fun m : ℝ => ∫ x in d..c, F (point x (-m))) atTop (𝓝 0) ∧
    Tendsto (fun m : ℝ => ∫ x in d..c, F (point x m)) atTop (𝓝 0) := by
  have hle (y : ℝ) (hy : c ≤ |y|) :
      ‖∫ x in d..c, F (point x y)‖ ≤ C/(1+y^2)*|c-d| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hdc.le] at hx
    exact hb x ⟨hx.1.le,hx.2⟩ y hy
  have hden : Tendsto (fun m : ℝ => 1+m^2) atTop atTop :=
    tendsto_atTop_mono (fun m => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have ht : Tendsto (fun m : ℝ => C/(1+m^2)*|c-d|) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_const_nhds (x := C)).div_atTop hden).mul_const |c-d|
  constructor
  · apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_ge_atTop c] with m hm
    simpa only [neg_sq] using hle (-m) (by rw [abs_neg]; exact hm.trans (le_abs_self _))
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop c] with m hm
  exact hle m (hm.trans (le_abs_self _))

private lemma shift (hdc : d < c)
    (ha : ∀ q : ℂ, d ≤ q.re → DifferentiableAt ℂ F q)
    (hci : Integrable (fun y => F (point c y)))
    (hdi : Integrable (fun y => F (point d y)))
    (hb : ∀ x ∈ Set.Icc d c, ∀ y : ℝ, c ≤ |y| → ‖F (point x y)‖ ≤ C/(1+y^2)) :
    (∫ y : ℝ, F (point c y)) = ∫ y : ℝ, F (point d y) := by
  obtain ⟨h₁,h₂⟩ := horizontal hdc hb
  have h₃ := intervalIntegral_tendsto_integral hci tendsto_neg_atTop_atBot tendsto_id
  have h₄ := intervalIntegral_tendsto_integral hdi tendsto_neg_atTop_atBot tendsto_id
  have he (m : ℝ) :
      (∫ x in d..c, F (point x (-m))) - (∫ x in d..c, F (point x m)) +
        Complex.I * (∫ y in -m..m, F (point c y)) -
        Complex.I * (∫ y in -m..m, F (point d y)) = 0 := by
    have hd : DifferentiableOn ℂ F
        (Set.uIcc (point d (-m)).re (point c m).re ×ℂ
        Set.uIcc (point d (-m)).im (point c m).im) := by
      intro q hq
      rw [point_re,point_re,Set.uIcc_of_le hdc.le] at hq
      exact (ha q hq.1.1).differentiableWithinAt
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      (point d (-m)) (point c m) hd
    simp only [point_re,point_im,smul_eq_mul] at h
    exact h
  have ht := ((h₁.sub h₂).add (h₃.const_mul Complex.I)).sub (h₄.const_mul Complex.I)
  have hz := tendsto_nhds_unique ht ((tendsto_const_nhds (x := (0:ℂ))).congr
    (fun m => (he m).symm))
  rw [sub_self,zero_add,sub_eq_zero] at hz
  exact mul_left_cancel₀ Complex.I_ne_zero hz

/-- Fourier inversion followed by a rectangular contour shift. -/
lemma shift_bound {r : ℝ → ℂ} (hdc : d < c) (hC : 0 < C) (hL : 0 < L)
    (hcont : Continuous r)
    (hl : ∀ q : ℂ, q.re = c →
      let f := fun L : ℝ => Complex.exp (-q*L) * r L
      IntegrableOn f (Set.Ici 0) ∧ (∫ L in Set.Ici 0, f L) = F q)
    (ha : ∀ q : ℂ, d ≤ q.re → AnalyticAt ℂ F q)
    (hb : ∀ q : ℂ, d ≤ q.re → (q.re = d ∨ c ≤ ‖q‖) → ‖F q‖ ≤ C/(1+q.im^2)) :
    ‖r L‖ ≤ C * Real.exp (d*L) := by
  have hbc (y : ℝ) : ‖F (point c y)‖ ≤ C/(1+y^2) := by
    simpa only [point_im] using hb (point c y) (by simpa using hdc.le)
      (.inr ((point_re _ _).symm.le.trans (Complex.re_le_norm _)))
  have hi := (vertical (fun y => (ha (point c y) (by simpa using hdc.le)).continuousAt) hbc).1
  let W := fun q : ℂ => Complex.exp (q*L) * F q
  have hW (q : ℂ) (hq : d ≤ q.re) : DifferentiableAt ℂ W q :=
    (show DifferentiableAt ℂ (fun t : ℂ => Complex.exp (t*L)) q by fun_prop).mul
      (ha q hq).differentiableAt
  have hw (x y : ℝ) : ‖W (point x y)‖ = Real.exp (x*L)*‖F (point x y)‖ := by
    simp [W,Complex.norm_exp]
  have hwc : Integrable (fun y => W (point c y)) := by
    refine (vertical (C := Real.exp (c*L)*C)
      (fun y => (hW (point c y) (by simpa using hdc.le)).continuousAt) ?_).1
    intro y
    rw [hw,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hbc _) (by positivity)
  have hwd (y : ℝ) : ‖W (point d y)‖ ≤ Real.exp (d*L)*C/(1+y^2) := by
    rw [hw,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa using hb (point d y) (by simp) (.inl (point_re _ _))
  obtain ⟨hd,hdi⟩ := vertical (fun y => (hW (point d y) (by simp)).continuousAt) hwd
  have hwh (x : ℝ) (hx : x ∈ Set.Icc d c) (y : ℝ) (hy : c ≤ |y|) :
      ‖W (point x y)‖ ≤ Real.exp (c*L)*C/(1+y^2) := by
    rw [hw,mul_div_assoc]
    refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx.2 hL.le))
      ?_ (norm_nonneg _) (by positivity)
    have hn : c ≤ ‖point x y‖ :=
      hy.trans (by simpa using Complex.abs_im_le_norm (point x y))
    simpa using hb (point x y) (by simpa using hx.1) (.inr hn)
  rw [invert hcont hl hi hL]
  change ‖|(2*Real.pi)⁻¹| • (∫ y : ℝ, W (point c y))‖ ≤ _
  rw [shift hdc hW hwc hd hwh,norm_smul,Real.norm_eq_abs,abs_abs,
    abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  apply (mul_le_mul_of_nonneg_left hdi (inv_pos.mpr Real.two_pi_pos).le).trans
  rw [inv_mul_le_iff₀ Real.two_pi_pos]
  nlinarith only [show 0 < Real.pi*C*Real.exp (d*L) by positivity]

end
end MayerRatios.Barrier.Dominance
