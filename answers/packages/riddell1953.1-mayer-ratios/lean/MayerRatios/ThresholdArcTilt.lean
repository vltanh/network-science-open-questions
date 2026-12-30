module

public import MayerRatios.ThresholdArcDeriv

@[expose] public section

namespace MayerRatios.Threshold.Curve

open Filter Topology MeasureTheory Complex Metric
open scoped Classical ComplexConjugate
noncomputable section

variable {a : ℝ} {τ : Measure ℝ}

/-- Exponential tilting preserves the sign at the left endpoint in the limit. -/
theorem sign_atBot (ht : Thresholds a τ) {f : ℝ → ℝ} (hf : Continuous f)
    (ha : f a < 0) (hu : ∀ t, f t ≤ 1) :
    ∃ b : ℝ, ∀ᶠ x : ℝ in atBot, (∫ t, Real.exp ((t-b)*x) * f t ∂τ) < 0 := by
  let := ht.law
  obtain ⟨r, hr, hr'⟩ := exists_between ha
  have he := hf.continuousWithinAt (s := Set.Ici a) |>.eventually (gt_mem_nhds hr)
  obtain ⟨c, hc, hfc⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp he
  obtain ⟨b, hb, hbc⟩ := exists_between (show a < c from hc)
  have hp : 0 < τ.real (Set.Iio b) :=
    ENNReal.toReal_pos (ht.support b hb).ne' (measure_ne_top τ _)
  have hm : Tendsto (fun x => Real.exp ((c-b)*x)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (sub_pos.mpr hbc))
  have hn : τ.real (Set.Iio b) * r < 0 := mul_neg_of_pos_of_neg hp hr'
  refine ⟨b, ?_⟩
  filter_upwards [eventually_le_atBot 0, hm.eventually (gt_mem_nhds (neg_pos.mpr hn))]
    with x hx hmx
  let K := Real.exp ((c-b)*x)
  let g := (Set.Iio b).indicator (fun _ => r)
  have hg : Integrable g τ := (integrable_const _).indicator measurableSet_Iio
  calc
    _ ≤ ∫ t, K + g t ∂τ := by
      apply integral_mono_ae (finite_integral ht (by fun_prop)) ((integrable_const _).add hg)
      filter_upwards [ht.bounds] with t ht'
      change Real.exp ((t-b)*x) * f t ≤ K + g t
      have hk : 0 ≤ K := (Real.exp_pos _).le
      by_cases h : t < b
      · have h₁ : f t ≤ r := le_of_lt (hfc (show t ∈ Set.Ico a c from
          ⟨ht'.1, h.trans hbc⟩))
        have h₂ := Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) hx)
        rw [show g t = r from Set.indicator_of_mem (Set.mem_Iio.mpr h) _]
        apply le_add_of_nonneg_of_le hk
        simpa using (mul_le_mul_of_nonpos_right h₂ (h₁.trans hr'.le)).trans
          (show 1 * f t ≤ r by simpa)
      · rw [show g t = 0 from Set.indicator_of_notMem (mt Set.mem_Iio.mp h) _, add_zero]
        by_cases hc' : t < c
        · have h₁ : f t < r := hfc (show t ∈ Set.Ico a c from ⟨ht'.1, hc'⟩)
          exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (h₁.trans hr').le).trans hk
        · refine (mul_le_of_le_one_right (Real.exp_pos _).le (hu t)).trans ?_
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right
            (sub_le_sub_right (le_of_not_gt hc') b) hx)
    _ < 0 := by
      unfold g
      rw [integral_add (integrable_const _) hg, integral_const, probReal_univ, one_smul,
        integral_indicator_const _ measurableSet_Iio, smul_eq_mul]
      exact (lt_neg_iff_add_neg).mp hmx

theorem logF_left (ht : Thresholds a τ) {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / a))
    {α : ℝ} (hα : a*y < α) (hp : α < Real.pi) :
    ∀ᶠ x : ℝ in atBot, (logF a τ (pt x y)).im < α := by
  have hs : Real.sin (a*y-α) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr hα) (by linarith [mul_pos ht.pos hy.1])
  obtain ⟨b, hb⟩ := sign_atBot ht (f := fun t => Real.sin (t*y-α)) (by fun_prop) hs
    (fun _ => Real.sin_le_one _)
  filter_upwards [hb] with x hx
  let s := pt x y
  let w := pt (-b*x) (-α)
  have hy' : s.im ∈ Set.Ico 0 (Real.pi / a) := by simpa [s] using Set.Ioo_subset_Ico_self hy
  have hi : (exp (w + logF a τ s)).im < 0 := by
    rw [exp_add, exp_logF ht hy', twist, integrate_im ht (by fun_prop)]
    convert hx using 2
    funext t
    simp only [s, w, exp_im, add_re, add_im, pt_re, pt_im, mul_re, mul_im, ofReal_re,
      ofReal_im]
    ring_nf
  rw [exp_im] at hi
  have hn := neg_of_mul_neg_right hi (Real.exp_pos _).le
  rw [add_im, show w.im = -α from pt_im _ _] at hn
  have hu := (logF_bounds ht hy').2
  rw [show s.im = y from pt_im _ _] at hu
  change (logF a τ s).im < α
  by_contra! hn'
  exact hn.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

theorem ray {x y α : ℝ} (hy : 0 < y) :
    Real.exp (log (pt x y)).re * Real.sin ((pt x y).arg - α) =
      y * Real.cos α - x * Real.sin α := by
  have hs : pt x y ∈ slitPlane := on_slit (by simpa using hy)
  have he : exp (log (pt x y) + pt 0 (-α)) = pt x y * exp (pt 0 (-α)) := by
    rw [exp_add, exp_log (slitPlane_ne_zero hs)]
  have hi := congrArg Complex.im he
  simpa [exp_im, exp_re, mul_im, log_im, sub_eq_add_neg, add_comm] using hi

theorem angle_eq (a : ℝ) (τ : Measure ℝ) (x y : ℝ) :
    angle a τ x y = (logF a τ (pt x y)).im - (pt x y).arg := by
  rw [angle, LogQ, sub_im, log_im]
  rfl

theorem angle_left (ht : Thresholds a τ) {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / a)) :
    ∀ᶠ x in atBot, angle a τ x y < 0 := by
  obtain ⟨α, ha, hp⟩ := exists_between ((lt_div_iff₀' ht.pos).mp hy.2)
  have hp' := (mul_pos ht.pos hy.1).trans ha
  have hs := Real.sin_pos_of_pos_of_lt_pi hp' hp
  filter_upwards [logF_left ht hy ha hp, eventually_lt_atBot (y*Real.cos α / Real.sin α)]
    with x hx hx'
  have he := sub_pos.mpr ((lt_div_iff₀ hs).mp hx')
  rw [← ray hy.1] at he
  have hlt : α < (pt x y).arg := by
    by_contra! h
    have harg : 0 ≤ (pt x y).arg := arg_nonneg_iff.mpr (by simpa using hy.1.le)
    exact he.not_ge (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr h) (by linarith)))
  rw [angle_eq]
  exact sub_neg.mpr (hx.trans hlt)

theorem angle_right (ht : Thresholds a τ) {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / a)) :
    ∀ᶠ x in atTop, 0 < angle a τ x y := by
  have hp := mul_pos ht.pos hy.1
  have hs := Real.sin_pos_of_pos_of_lt_pi hp ((lt_div_iff₀' ht.pos).mp hy.2)
  filter_upwards [eventually_gt_atTop (y*Real.cos (a*y) / Real.sin (a*y))] with x hx
  have he := sub_neg.mpr ((div_lt_iff₀ hs).mp hx)
  rw [← ray hy.1] at he
  have hlt : (pt x y).arg < a*y := by
    by_contra! h
    have harg := Complex.arg_le_pi (pt x y)
    exact he.not_ge (mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr h) (by linarith)))
  rw [angle_eq]
  have hlo := (logF_bounds ht (s := pt x y) (by simpa using Set.Ioo_subset_Ico_self hy)).1
  rw [pt_im] at hlo
  exact sub_pos.mpr (hlt.trans_le hlo)

theorem zero_angle (ht : Thresholds a τ) (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s)
    {y : ℝ} (hy : y ∈ Set.Ioo 0 (Real.pi / a)) : ∃! x, angle a τ x y = 0 := by
  obtain ⟨b, hb⟩ := (angle_left ht hy).exists
  obtain ⟨c, hc⟩ := ((angle_right ht hy).and (eventually_ge_atTop b)).exists
  have hh : Continuous (fun x => angle a τ x y) :=
    continuous_iff_continuousAt.mpr fun x => (angle_deriv ht hd hy x).continuousAt
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hc.2 hh.continuousOn
    (show (0:ℝ) ∈ Set.Icc (angle a τ b y) (angle a τ c y) from ⟨hb.le, hc.1.le⟩)
  exact ⟨x, hx, fun x' hx' => (angle_mono ht hd hy).injective (hx'.trans hx.symm)⟩

end
end MayerRatios.Threshold.Curve
