module

public import MayerRatios.ThresholdLogKernel

@[expose] public section

namespace MayerRatios.Threshold.LogCurve

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

variable {a : ℝ} {G : ℂ → ℂ} {u D : ℝ → ℝ} {z : ℂ}

/-- Compactness on a closed parameter ball bounds the derivative kernel uniformly. -/
lemma value_derivative (ha : 0 < a) (hc : Arc a G u D) (hz : z ∈ domain D) :
    HasDerivAt (value a D)
      ((∫ y in Set.Icc 0 (Real.pi/a), (D y:ℂ)/(1+z*(D y:ℂ))) / Real.pi) z := by
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((isOpen_domain D).mem_nhds hz)
  have hn := Metric.closedBall_mem_nhds z hr
  let I := Set.Icc 0 (Real.pi/a)
  have hk := kernel_continuous ha hc hK
  obtain ⟨C,hC⟩ := ((isCompact_closedBall z r).prod isCompact_Icc).exists_bound_of_continuousOn hk
  have hg (w : ℂ) (hw : w ∈ domain D) :
      IntegrableOn (fun y => Complex.log (1+w*(D y:ℂ))) I :=
    (log_continuous ha hc hw).integrableOn_compact isCompact_Icc
  have hd : ContinuousOn (fun y => (D y:ℂ)/(1+z*(D y:ℂ))) I :=
    hk.comp (f := fun y => (z,y)) (by fun_prop)
      (fun _ h => ⟨Metric.mem_closedBall_self hr.le,h⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict I)
    (F := fun w y => Complex.log (1+w*(D y:ℂ)))
    (F' := fun w y => (D y:ℂ)/(1+w*(D y:ℂ)))
    (bound := fun _ => C) hn ?_ (hg z hz)
    (hd.integrableOn_compact isCompact_Icc).aestronglyMeasurable ?_
    (integrableOn_const isCompact_Icc.measure_ne_top) ?_).2.div_const (Real.pi:ℂ)
  · filter_upwards [hn] with w hw
    exact (hg w (hK hw)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact fun w hw => hC (w,y) ⟨hw,hy⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact fun w hw => log_derivative ha hc (hK hw) hy

lemma analytic_value (ha : 0 < a) (hc : Arc a G u D) :
    AnalyticOnNhd ℂ (value a D) (domain D) :=
  DifferentiableOn.analyticOnNhd (fun _ hz =>
    (value_derivative ha hc hz).differentiableAt.differentiableWithinAt) (isOpen_domain D)

/-- At nonnegative real activity the logarithmic integral is real and nonnegative. -/
lemma real_value (ha : 0 < a) (hc : Arc a G u D) {x : ℝ} (hx : 0 ≤ x) :
    (value a D x).im = 0 ∧ 0 ≤ (value a D x).re := by
  have he : value a D x = Complex.ofReal
      ((∫ y in Set.Icc 0 (Real.pi/a), Real.log (1+x*D y)) / Real.pi) := by
    rw [value,Complex.ofReal_div,← integral_complex_ofReal]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    rw [Complex.ofReal_log (add_nonneg zero_le_one (mul_nonneg hx (heights ha hc hy).1)),
      Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul]
  rw [he,Complex.ofReal_im,Complex.ofReal_re]
  refine ⟨rfl,div_nonneg ?_ Real.pi_pos.le⟩
  exact setIntegral_nonneg measurableSet_Icc fun y hy =>
    Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg hx (heights ha hc hy).1))

lemma real_derivative (ha : 0 < a) (hc : Arc a G u D) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (value a D)
      (((∫ y in Set.Icc 0 (Real.pi/a), D y / (1+x*D y)) / Real.pi : ℝ) : ℂ) x := by
  simp only [Complex.ofReal_div,← integral_complex_ofReal,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_mul]
  exact value_derivative ha hc (nonneg_mem ha hc hx)

end
end MayerRatios.Threshold.LogCurve
