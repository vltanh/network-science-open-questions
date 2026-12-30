module

public import MayerRatios.ThresholdDefs
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace MayerRatios.Threshold

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {a : ℝ} {τ : Measure ℝ}

private lemma exp_bound (ha : 0 < a) {M t : ℝ} {s : ℂ}
    (hs : s.re ≤ M) (ht : t ∈ Set.Icc a (2*a)) :
    ‖Complex.exp ((t:ℂ)*s)‖ ≤ Real.exp (2*a*max M 0) := by
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_left (hs.trans (le_max_left M 0)) (ha.le.trans ht.1)).trans
    (mul_le_mul_of_nonneg_right ht.2 (le_max_right M 0))

private lemma dexp_bound (ha : 0 < a) {M t : ℝ} {s : ℂ}
    (hs : s.re ≤ M) (ht : t ∈ Set.Icc a (2*a)) :
    ‖(t:ℂ)*Complex.exp ((t:ℂ)*s)‖ ≤ 2*a*Real.exp (2*a*max M 0) := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (ha.le.trans ht.1)]
  exact mul_le_mul ht.2 (exp_bound ha hs ht) (norm_nonneg _) (by positivity)

/-- The exponential and its derivative are integrable on the compact threshold range. -/
lemma integrable_threshold (ht : Thresholds a τ) (s : ℂ) :
    Integrable (fun t : ℝ => Complex.exp ((t:ℂ)*s)) τ ∧
      Integrable (fun t : ℝ => (t:ℂ)*Complex.exp ((t:ℂ)*s)) τ := by
  let := ht.law
  constructor
  · refine (integrable_const (Real.exp (2*a*max s.re 0))).mono' ?_ ?_
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    filter_upwards [ht.bounds] with t ht'
    exact exp_bound ht.pos (le_refl _) ht'
  refine (integrable_const (2*a*Real.exp (2*a*max s.re 0))).mono' ?_ ?_
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  filter_upwards [ht.bounds] with t ht'
  exact dexp_bound ht.pos (le_refl _) ht'

/-- Differentiate the threshold exponential under the probability integral. -/
lemma derivative_threshold (ht : Thresholds a τ) (s : ℂ) : HasDerivAt (F τ) (dF τ s) s := by
  let := ht.law
  have hn : {z : ℂ | z.re < s.re+1} ∈ 𝓝 s :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (lt_add_one _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z (t : ℝ) => Complex.exp ((t:ℂ)*z))
    (F' := fun z (t : ℝ) => (t:ℂ)*Complex.exp ((t:ℂ)*z))
    (bound := fun _ => 2*a*Real.exp (2*a*max (s.re+1) 0)) hn
    (.of_forall fun z => (integrable_threshold ht z).1.aestronglyMeasurable)
    (integrable_threshold ht s).1 (integrable_threshold ht s).2.aestronglyMeasurable
    ?_ (integrable_const _) (.of_forall fun t z _ => ?_)).2
  · filter_upwards [ht.bounds] with t ht'
    exact fun z hz => dexp_bound ht.pos (le_of_lt hz) ht'
  simpa only [mul_one,mul_comm (Complex.exp _)] using
    ((hasDerivAt_id' z).const_mul (t:ℂ)).cexp

/-- Values on the real axis are integrals of real exponentials. -/
lemma threshold_real (τ : Measure ℝ) (x : ℝ) :
    F τ x = Complex.ofReal (∫ t, Real.exp (t*x) ∂τ) ∧
    dF τ x = Complex.ofReal (∫ t, t*Real.exp (t*x) ∂τ) := by
  simp only [F,dF,← integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_exp,and_self]

/-- The moment generating function and its derivative are positive on the real axis. -/
lemma positive_threshold (ht : Thresholds a τ) (x : ℝ) :
    0 < (F τ x).re ∧ 0 < (dF τ x).re := by
  let := ht.law
  have hi : Integrable (fun t => Real.exp (t*x)) τ := by
    simpa only [← Complex.ofReal_mul,← Complex.ofReal_exp,RCLike.re_to_complex,
      Complex.ofReal_re] using (integrable_threshold ht x).1.re
  have hi' : Integrable (fun t => t*Real.exp (t*x)) τ := by
    simpa only [← Complex.ofReal_mul,← Complex.ofReal_exp,RCLike.re_to_complex,
      Complex.ofReal_re] using (integrable_threshold ht x).2.re
  rw [(threshold_real τ x).1,(threshold_real τ x).2,Complex.ofReal_re,Complex.ofReal_re]
  have hp := integral_exp_pos hi
  refine ⟨hp,(mul_pos ht.pos hp).trans_le ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae (hi.const_mul a) hi' ?_
  filter_upwards [ht.bounds] with t ht'
  exact mul_le_mul_of_nonneg_right ht'.1 (Real.exp_pos _).le

/-- The threshold law gives exponential decay and uniform derivative bounds on left half-planes. -/
lemma analytic_threshold (ht : Thresholds a τ) : Transform a (F τ) := by
  let := ht.law
  refine ⟨ht.pos,fun z => (derivative_threshold ht z).differentiableAt,?_,?_,?_,?_⟩
  · intro x
    rw [(threshold_real τ x).1,Complex.ofReal_im]
  · intro x
    rw [(derivative_threshold ht _).deriv,(threshold_real τ x).2,Complex.ofReal_im]
  · intro s hs
    have hb : ∀ᵐ (t : ℝ) ∂τ, ‖Complex.exp ((t:ℂ)*s)‖ ≤ Real.exp (a*s.re) := by
      filter_upwards [ht.bounds] with t ht'
      rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right ht'.1 hs)
    simpa [F] using norm_integral_le_of_norm_le_const hb
  intro M
  have ha := ht.pos
  refine ⟨2*a*Real.exp (2*a*max M 0),by positivity,fun s hs => ?_⟩
  rw [(derivative_threshold ht _).deriv]
  have hb := ht.bounds.mono (fun _ h => dexp_bound ht.pos hs h)
  simpa [dF] using norm_integral_le_of_norm_le_const hb

end
end MayerRatios.Threshold
