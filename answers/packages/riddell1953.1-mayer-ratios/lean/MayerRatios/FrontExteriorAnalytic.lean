module

public import MayerRatios.FrontGrand
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

namespace MayerRatios.Front.Exterior

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

open Shore
variable {d : ℕ} {f a : Space d → ℝ} {L : ℝ}

lemma analytic_average {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {J : X → ℂ → ℂ} {B : ℝ} (hm : ∀ z, Measurable (fun x => J x z))
    (hd : ∀ x, Differentiable ℂ (J x))
    (hb : ∀ x z, ‖z‖ ≤ L → ‖J x z‖ ≤ B) :
    AnalyticOnNhd ℂ (fun z => ∫ x, J x z ∂μ) (ball 0 L) := by
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_ball
  intro z hz
  have hz' := mem_ball_zero_iff.mp hz
  let r := (L - ‖z‖)/2
  have hr : 0 < r := half_pos (sub_pos.mpr hz')
  have hmd : Measurable (fun x => deriv (J x) z) := by
    apply measurable_of_tendsto_metrizable' (f := fun t x => t⁻¹ • (J x (z+t) - J x z))
      (𝓝[≠] (0:ℂ)) (fun t => measurable_const.mul ((hm (z+t)).sub (hm z)))
    exact tendsto_pi_nhds.mpr fun x => hasDerivAt_iff_tendsto_slope_zero.mp (hd x z).hasDerivAt
  have hInt : Integrable (fun x => J x z) μ := by
    exact (integrable_const B).mono' (hm z).aestronglyMeasurable
      (Eventually.of_forall fun x => hb x z hz'.le)
  have hC (x : X) (w : ℂ) (hw : w ∈ ball z r) : ‖deriv (J x) w‖ ≤ B / r := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hd x).diffContOnCl
    intro y hy
    apply hb x y
    rw [← dist_zero_right y]
    refine (dist_triangle y w 0).trans ?_
    rw [mem_sphere.mp hy]
    have h := dist_triangle w z 0
    rw [dist_zero_right z] at h
    linarith only [h,mem_ball.mp hw,show 2 * r = L - ‖z‖ by unfold r; ring]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w x => J x w) (F' := fun w x => deriv (J x) w)
    (bound := fun _ => B / r) (ball_mem_nhds z hr)
    (Eventually.of_forall fun w => (hm w).aestronglyMeasurable)
    hInt hmd.aestronglyMeasurable (Eventually.of_forall hC) (integrable_const _)
    (Eventually.of_forall fun x w _ => (hd x w).hasDerivAt)
  exact h.2.differentiableAt.differentiableWithinAt

open scoped NNReal

lemma grand_entire (hf : Repulsive f) (ha : Field a) :
    Differentiable ℂ (grand f a) ∧ ∀ z, ‖grand f a z‖ ≤ Real.exp ((∫ x, a x)*‖z‖) := by
  have hg := Fields.coeff_range hf ha
  have hs := Finite.gas_summable _ _ hg
  constructor
  · let c := fun n => (Fields.coeff f a n : ℂ)
    let p := FormalMultilinearSeries.ofScalars ℂ c
    have he : grand f a = p.sum :=
      funext fun x => (FormalMultilinearSeries.ofScalars_sum_eq c x).symm
    rw [he]
    intro z
    let r : ℝ≥0 := ‖z‖₊ + 1
    have hb : 0 < r := by unfold r; positivity
    have hv : (r : ENNReal) ≤ p.radius := by
      refine p.le_radius_of_summable ?_
      simpa only [p,c,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,
        Complex.norm_real,Real.norm_of_nonneg r.coe_nonneg] using (hs (r:ℂ)).norm
    have h₁ := p.hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr hb).trans_le hv)
    apply (h₁.analyticAt_of_mem _).differentiableAt
    rw [Metric.mem_eball,edist_zero_right]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < r by unfold r; simp)) hv
  · intro z
    refine (norm_tsum_le_tsum_norm (hs z).norm).trans ?_
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    refine (hs z).norm.tsum_le_tsum (fun n => ?_) (Real.summable_pow_div_factorial _)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hg n).1,norm_pow,mul_pow,
      ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (hg n).2 (by positivity)

lemma real_grand (f a : Space d → ℝ) (x : ℝ) :
    grand f a x = (part f (fun y => x*a y) : ℂ) := by
  rw [grand,part,Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  have he (Y : Fin n → Space d) : weighted f (fun y => x*a y) Y = x^n * weighted f a Y := by
    simp [weighted, Finset.prod_mul_distrib, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul,Fields.coeff,mul_div_assoc,Complex.ofReal_mul,Complex.ofReal_pow,
    mul_comm]

end
end MayerRatios.Front.Exterior
