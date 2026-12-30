module

public import MayerRatios.ThresholdGerm

@[expose] public section

namespace MayerRatios.Threshold

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped NNReal

variable {a : ℝ} {G : ℂ → ℂ} {u D : ℝ → ℝ}

/-- Moments of the push-forward of the weighted length measure. -/
def integralMoment (a : ℝ) (D : ℝ → ℝ) (n : ℕ) :=
  (∫ y in Set.Icc 0 (Real.pi/a), D y ^ (n+1)) / Real.pi

lemma Arc.range (hc : Arc a G u D) {y : ℝ} (hy : y ∈ Set.Icc 0 (Real.pi/a)) :
    0 ≤ D y ∧ D y ≤ D 0 := by
  have h := hy.1.trans hy.2
  exact ⟨hc.last ▸ hc.anti.antitoneOn hy ⟨h,le_rfl⟩ hy.2,
    hc.anti.antitoneOn ⟨le_rfl,h⟩ hy hy.1⟩

lemma Arc.start_pos (hc : Arc a G u D) (ha : 0 < a) : 0 < D 0 := by
  have h := div_pos Real.pi_pos ha
  exact hc.last ▸ hc.anti ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h

lemma expansion (hc : Arc a G u D) (ha : 0 < a) {x : ℝ} (hx : |x| < (D 0)⁻¹) :
    HasSum (fun n => integralMoment a D n * x^n) (stieltjes a D x) := by
  have hd := hc.start_pos ha
  have h : |x| * D 0 < 1 := by
    simpa using (lt_div_iff₀ hd).mp (show |x| < 1 / D 0 by simpa using hx)
  let I := Set.Icc 0 (Real.pi/a)
  let b := fun (n : ℕ) (_ : ℝ) => D 0 * (|x| * D 0)^n
  have he : HasSum (fun n => ∫ y in I, (D y)^(n+1) * x^n)
      (∫ y in I, D y/(1-x*D y)) := by
    refine hasSum_integral_of_dominated_convergence
      (F := fun n y => D y^(n+1)*x^n) b (fun n => ?_) (fun n => ?_)
      (Eventually.of_forall fun _ => ((summable_geometric_of_lt_one
        (by positivity : 0 ≤ |x| * D 0) h).mul_left _)) ?_ ?_
    · exact ((hc.contD.pow _).mul continuousOn_const).aestronglyMeasurable measurableSet_Icc
    · filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (0:ℝ)) (b := Real.pi/a))] with y hy
      obtain ⟨hn,hu⟩ := hc.range hy
      simp only [norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg hn,b]
      rw [mul_pow,show D 0 * (|x| ^ n * D 0 ^ n) = D 0^(n+1) * |x|^n by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hu _) (by positivity)
    · exact integrableOn_const (C := ∑' n : ℕ, D 0 * (|x| * D 0)^n) isCompact_Icc.measure_ne_top
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    obtain ⟨hn,hu⟩ := hc.range hy
    have hm : |x*D y| < 1 := by
      rw [abs_mul,abs_of_nonneg hn]
      exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_lt h
    rw [div_eq_mul_inv]
    refine ((hasSum_geometric_of_abs_lt_one hm).mul_left (D y)).congr_fun fun n => ?_
    rw [mul_pow]
    ring
  unfold stieltjes
  refine (he.div_const Real.pi).congr_fun fun n => ?_
  rw [integral_mul_const,integralMoment]
  unfold I
  ring

lemma coefficient_derivs (hc : Arc a G u D) (ha : 0 < a) :
    ∃ v : ℝ → ℝ, AnalyticAt ℝ v 0 ∧
      (∀ᶠ x in 𝓝 (0:ℝ), v x = stieltjes a D x) ∧
      ∀ n : ℕ, iteratedDeriv n v 0 = (n.factorial:ℝ) * integralMoment a D n := by
  have hd := hc.start_pos ha
  let f := integralMoment a D
  let p := FormalMultilinearSeries.ofScalars ℝ f
  let r := (D 0)⁻¹/2
  have hr : 0 < r := half_pos (inv_pos.mpr hd)
  have hp : 0 < p.radius := by
    let R : ℝ≥0 := ⟨r,hr.le⟩
    refine (ENNReal.coe_pos.mpr (show 0 < R from hr)).trans_le (p.le_radius_of_summable ?_)
    have h := (expansion hc ha (x := r) (by rw [abs_of_pos hr]; exact half_lt_self (inv_pos.mpr hd))).summable.norm
    change Summable (fun n => ‖p n‖ * r^n)
    simpa only [p,f,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,
      Real.norm_of_nonneg hr.le] using h
  have hh := p.hasFPowerSeriesOnBall hp
  refine ⟨p.sum,hh.analyticAt,?_,?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0:ℝ) (inv_pos.mpr hd)] with x hx
    exact (FormalMultilinearSeries.ofScalars_sum_eq f x).trans
      (expansion hc ha (by simpa [Metric.mem_ball] using hx)).tsum_eq
  intro n
  rw [iteratedDeriv_eq_iteratedFDeriv,← hh.factorial_smul]
  simp only [p,f,FormalMultilinearSeries.ofScalars_apply_eq,one_pow,smul_eq_mul,
    mul_one,nsmul_eq_mul]

lemma moments_eq {τ : Measure ℝ} (ht : Thresholds a τ)
    (hc : Arc a (F τ) u D) (hr : residue a (F τ) D) :
    ∀ n, moment (thresholdGas τ) n = integralMoment a D n := by
  obtain ⟨q,hq,_,hd,hneg⟩ := Jacobi.germ (thresholdTransform ht).1
  obtain ⟨v,hv,he,hvc⟩ := coefficient_derivs hc ht.pos
  have hu : deriv q =ᶠ[𝓝 0] v := by
    apply (hq.deriv.frequently_eq_iff_eventually_eq hv).mp
    apply Frequently.filter_mono _ (nhdsLT_le_nhdsNE 0)
    apply Eventually.frequently
    filter_upwards [stieltjes_germ ht hq hneg hr,he.filter_mono nhdsWithin_le_nhds]
      with x hx hx' using hx.trans hx'.symm
  intro n
  apply mul_left_cancel₀ (show (n.factorial:ℝ) ≠ 0 by positivity)
  rw [← hd,← hvc,iteratedDeriv_succ',hu.iteratedDeriv_eq]

end
end MayerRatios.Threshold
