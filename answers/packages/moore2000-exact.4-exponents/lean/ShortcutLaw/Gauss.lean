module

public import ShortcutLaw.Compound

@[expose] public section
open Finset PowerSeries Filter Topology
open scoped PowerSeries
open scoped Classical
noncomputable section

namespace ShortcutLaw

variable {V : Type}

private theorem Npos (n : ℕ) : 0 < N n := by unfold N; positivity

private theorem scale : Tendsto (fun n => Real.sqrt (N n)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun _ => le_add_of_nonneg_right
    (show (0:ℝ) ≤ 1 from zero_le_one) : ∀ n : ℕ, (n:ℝ) ≤ N n) tendsto_natCast_atTop_atTop)

private theorem cancel (n : ℕ) (x b : ℝ) :
    N n * (b * (x / Real.sqrt (N n))^2) = b * x^2 := by
  rw [div_pow,Real.sq_sqrt (Npos n).le]
  have := Npos n
  field_simp

/-- The cubic error vanishes on the inverse square root scale. See `lem:expansion`. -/
theorem expansion (f : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (B b : ℝ)
    (he : ∀ n x, |f n x - (v n * x^2)| ≤ B * |x|^3)
    (hv : Tendsto v atTop (𝓝 b)) (x : ℝ) :
    Tendsto (fun n => N n * f n (x / Real.sqrt (N n))) atTop (𝓝 (b * x^2)) := by
  have lim : Tendsto (fun n => N n * f n (x / Real.sqrt (N n)) - v n * x^2) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun n => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := B * |x|^3)).div_atTop scale)
    intro n
    rw [sub_zero,Real.norm_eq_abs,←cancel n x (v n),←mul_sub,abs_mul,abs_of_pos (Npos n)]
    apply (mul_le_mul_of_nonneg_left (he n _) (Npos n).le).trans
    have h : 0 < Real.sqrt (N n) := Real.sqrt_pos.mpr (Npos n)
    rw [abs_div,abs_of_pos h,div_pow,pow_succ (Real.sqrt (N n)) 2,Real.sq_sqrt (Npos n).le]
    have := Npos n
    exact le_of_eq (by field_simp)
  have hh := lim.add (hv.mul_const (x^2))
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  exact sub_add_cancel _ _

/-- The rescaled truncated integrands converge at each real argument. See `lem:pointwise`. -/
theorem pointwise (u w : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (B a b : ℝ)
    (he : Estimates u w v B a) (hv : Tendsto v atTop (𝓝 b)) (x : ℝ) :
    Tendsto (fun n => phase u w n (x / Real.sqrt (N n))) atTop
      (𝓝 (Real.exp (-(b/2) * x^2))) := by
  have hx := expansion u (fun n => -(v n/2)) B (-(b/2)) he.quad (hv.div_const 2).neg x
  have hw := expansion w (fun _ => 0) B 0 (by simpa using he.cubic) tendsto_const_nhds x
  have h₁ := Real.continuous_exp.continuousAt.tendsto.comp hx
  have h₂ := Real.continuous_cos.continuousAt.tendsto.comp hw
  have ev : ∀ᶠ n in atTop, |x / Real.sqrt (N n)| ≤ Real.pi :=
    ((tendsto_const_nhds (x := x)).div_atTop scale).abs.eventually
      (ge_mem_nhds (by simpa using Real.pi_pos : |(0:ℝ)| < Real.pi))
  have lim := h₁.mul h₂
  simp only [zero_mul,Real.cos_zero,mul_one] at lim
  refine lim.congr' ?_
  filter_upwards [ev] with n hn
  simp only [Function.comp_apply,phase,ite_eq_left hn]

open MeasureTheory

/-- Gaussian domination gives the normalized integral limit. See `thm:gaussian`. -/
theorem gaussian (u w : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (B a b : ℝ)
    (he : Estimates u w v B a) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => Real.sqrt (N n) * ∫ x, phase u w n x) atTop
      (𝓝 (Real.sqrt (Real.pi / (b/2)))) := by
  let F (n : ℕ) (x : ℝ) := phase u w n (x / Real.sqrt (N n))
  have meas (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    apply Measurable.aestronglyMeasurable
    have h : Measurable (phase u w n) :=
      Measurable.ite (measurableSet_le (continuous_abs.measurable) measurable_const)
        ((Real.continuous_exp.comp (continuous_const.mul (he.cont n).1)).mul
        (Real.continuous_cos.comp (continuous_const.mul (he.cont n).2))).measurable
        measurable_const
    exact h.comp (measurable_id.div_const _)
  have bound (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ Real.exp (-a * x^2) := by
    refine Eventually.of_forall fun x => ?_
    unfold F phase
    split
    · next h =>
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      refine (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)).trans ?_
      exact Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_left (he.peak n _ h) (Npos n).le).trans_eq (cancel n x (-a)))
    · rw [norm_zero]
      exact (Real.exp_pos _).le
  have lim := tendsto_integral_of_dominated_convergence _ meas (integrable_exp_neg_mul_sq he.pos)
    bound (Eventually.of_forall (pointwise u w v B a b he hv))
  rw [integral_gaussian] at lim
  apply lim.congr'
  filter_upwards with n
  unfold F
  rw [Measure.integral_comp_div,abs_of_nonneg (Real.sqrt_nonneg _),smul_eq_mul]

end ShortcutLaw
