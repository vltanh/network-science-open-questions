module

public import MayerRatios.SectorDefs
public import MayerRatios.ThresholdCut

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology MeasureTheory Threshold
open scoped Classical
noncomputable section

namespace Pressure

open LogCurve

variable {G : ℂ → ℂ} {u D : ℝ → ℝ} {z : ℂ}

lemma included (hc : Arc 1 G u D) (hz : 0 < z.re) : z ∈ domain D :=
  Or.inr ((neg_lt_zero.mpr (inv_pos.mpr (height_pos zero_lt_one hc))).trans hz)

private lemma denominator (z : ℂ) (t : ℝ) : 1 + t*z.re ≤ ‖1+z*(t:ℂ)‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp [Complex.mul_re,mul_comm]

lemma real_pos (hc : Arc 1 G u D) (hz : 0 < z.re) : 0 < (value 1 D z).re := by
  let g := fun y => (Complex.log (1+z*(D y:ℂ))).re
  have hL : 0 < Real.pi / 1 := by simpa using Real.pi_pos
  have hl := log_continuous zero_lt_one hc (included hc hz)
  have hi : IntegrableOn (fun y => Complex.log (1+z*(D y:ℂ))) (Set.Icc 0 (Real.pi / 1)) :=
    hl.integrableOn_compact isCompact_Icc
  have hg : ContinuousOn g (Set.Icc 0 (Real.pi / 1)) :=
    Complex.continuous_re.comp_continuousOn hl
  have he : (value 1 D z).re = (∫ y in Set.Icc 0 (Real.pi / 1), g y) / Real.pi := by
    rw [value,Complex.div_ofReal_re]
    exact congrArg (· / Real.pi) (integral_re hi).symm
  rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL.le]
  refine div_pos (intervalIntegral.integral_pos hL hg ?_ ?_) Real.pi_pos
  · intro y hy
    unfold g
    rw [Complex.log_re]
    have h := (heights zero_lt_one hc (Set.Ioc_subset_Icc_self hy)).1
    exact Real.log_nonneg ((le_add_of_nonneg_right (mul_nonneg h hz.le)).trans
      (denominator _ _))
  refine ⟨0,Set.left_mem_Icc.mpr hL.le,?_⟩
  unfold g
  rw [Complex.log_re]
  exact Real.log_pos ((lt_add_of_pos_right _ (mul_pos (height_pos zero_lt_one hc) hz)).trans_le
    (denominator _ _))

lemma derivative_bound (hc : Arc 1 G u D) (hz : 0 < z.re) :
    ‖deriv (value 1 D) z‖ ≤ 1 / z.re := by
  have hb (y : ℝ) (hy : y ∈ Set.Icc 0 (Real.pi / 1)) :
      ‖(D y:ℂ)/(1+z*(D y:ℂ))‖ ≤ 1 / z.re := by
    have hy₀ := (heights zero_lt_one hc hy).1
    have hn := denominator z (D y)
    have hp : 0 < ‖1+z*(D y:ℂ)‖ :=
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hy₀ hz.le)).trans_le hn
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hy₀,div_le_div_iff₀ hp hz,one_mul]
    exact (le_add_of_nonneg_left zero_le_one).trans hn
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) isCompact_Icc.measure_lt_top hb
  rw [Real.volume_real_Icc_of_le (by positivity),div_one,sub_zero] at hi
  rw [(value_derivative zero_lt_one hc (included hc hz)).deriv,norm_div,
    Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,div_le_iff₀ Real.pi_pos,div_one]
  exact hi

lemma motion (hc : Arc 1 G u D) {a : ℝ} (ha : 0 < a) (hz : 0 < z.re) :
    ‖value 1 D z - value 1 D a‖ ≤ ‖z - a‖ / min a z.re := by
  let m := min a z.re
  have hm := lt_min ha hz
  have hs : Convex ℝ {w : ℂ | m ≤ w.re} := convex_halfSpace_ge Complex.reLm.isLinear m
  have hd (w : ℂ) (hw : m ≤ w.re) : DifferentiableAt ℂ (value 1 D) w :=
    (value_derivative zero_lt_one hc (included hc (hm.trans_le hw))).differentiableAt
  have hb (w : ℂ) (hw : m ≤ w.re) : ‖deriv (value 1 D) w‖ ≤ 1 / m :=
    (derivative_bound hc (hm.trans_le hw)).trans (one_div_le_one_div_of_le hm hw)
  rw [div_eq_inv_mul,← one_div]
  exact hs.norm_image_sub_le_of_norm_deriv_le hd hb (show m ≤ (a:ℂ).re from min_le_left _ _)
    (show m ≤ z.re from min_le_right a z.re)

end Pressure

/-- The analytic root moves by at most the relative change of activity
measured at the smaller real part. -/
theorem pressureDisk {τ : Measure ℝ} (ht : Thresholds 1 τ) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P {z | 0 < z.re} ∧
      (∀ z : ℂ, 0 < z.re → 0 < (P z).re ∧ P z = z * kernel τ (P z)) ∧
      (∀ a : ℝ, 0 < a → (P a).im = 0) ∧
      ∀ (a : ℝ) (z : ℂ), 0 < a → 0 < z.re →
        ‖P z - P a‖ ≤ ‖z - a‖ / min a z.re := by
  obtain ⟨u,D,hc,hr,_,_⟩ := curve ht
  have ha := LogCurve.analytic_value ht.pos hc
  have hp := inv_pos.mpr (LogCurve.height_pos ht.pos hc)
  have he := equation ht hp (P := pressureIntegral 1 D) ha (pressure_germ ht hc hr)
  refine ⟨LogCurve.value 1 D,ha.mono (fun _ hz => Pressure.included hc hz),?_,?_,?_⟩
  · exact fun z hz => ⟨Pressure.real_pos hc hz,he z (Pressure.included hc hz)⟩
  · exact fun _ hx => (LogCurve.real_value ht.pos hc hx.le).1
  exact fun _ _ hx hz => Pressure.motion hc hx hz

end
end MayerRatios.Sector
