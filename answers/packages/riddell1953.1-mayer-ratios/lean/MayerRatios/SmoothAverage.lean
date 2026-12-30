module

public import MayerRatios.SmoothDefs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology MeasureTheory
open scoped Classical ContDiff
noncomputable section

namespace Averaging

variable {u : Jets}

lemma integral (hu : Density u) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    (∫ t, g t ∂measure u) = ∫ t, u 0 t • g t := by
  rw [measure,integral_withDensity_eq_integral_toReal_smul
    (u 0).continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun t => by simp only [ENNReal.toReal_ofReal (hu.nonneg t)])

lemma integrable (hu : Density u) : Integrable (fun t => u 0 t) := by
  by_contra hn
  exact one_ne_zero (hu.mass.symm.trans (integral_undef hn))

lemma probability (hu : Density u) : IsProbabilityMeasure (measure u) := by
  rw [isProbabilityMeasure_iff,measure,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,← ofReal_integral_eq_lintegral_ofReal (integrable hu)
      (Eventually.of_forall hu.nonneg),hu.mass,ENNReal.ofReal_one]

lemma bounds (hu : Density u) : ∀ᵐ x ∂measure u, x ∈ Set.Icc (1:ℝ) 2 := by
  apply (ae_withDensity_iff (u 0).continuous.measurable.ennreal_ofReal).mpr
  refine ae_of_all _ fun x hx => ?_
  by_contra h
  exact hx (by rw [hu.support 0 x h, ENNReal.ofReal_zero])

end Averaging

/-- The transform of a smooth density at a complex argument. -/
theorem kernelAverage {u : Jets} (hu : Density u) (s : ℂ) :
    kernel (measure u) s = average u s := by
  rw [kernel,Threshold.F,Averaging.integral hu,average]
  exact integral_congr_ae (ae_of_all _ fun t => by simp only [Complex.real_smul])

namespace Averaging

def clip : ℝ → Peaks.Interval := Set.projIcc 1 2 (by norm_num)

lemma cont_clip : Continuous clip := continuous_projIcc

def push (u : Family) : Laws :=
  ⟨(measure u.val).map clip,(Measure.isProbabilityMeasure_map_iff
    cont_clip.measurable.aemeasurable).mpr (probability u.property)⟩

lemma law_push (u : Family) : law (push u) = measure u.val := by
  change Measure.map Subtype.val ((measure u.val).map clip) = _
  rw [Measure.map_map measurable_subtypeVal cont_clip.measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [bounds u.property] with x hx
  simp only [Function.comp_apply,clip,Set.projIcc_of_mem _ hx,id_eq]

lemma test (g : BoundedContinuousFunction Peaks.Interval ℝ) (u : Family) :
    (∫ t, g t ∂(push u : Measure Peaks.Interval)) =
      ∫ t in Set.Icc (1:ℝ) 2, u.val 0 t * g (clip t) := by
  change (∫ t, g t ∂(measure u.val).map clip) = _
  rw [integral_map cont_clip.measurable.aemeasurable g.continuous.aestronglyMeasurable,
    integral u.property]
  simp only [smul_eq_mul]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
    rw [u.property.support 0 t ht,zero_mul])).symm

lemma cont_push : Continuous push := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  simp_rw [test]
  have ht : Tendsto (fun v : Family => v.val 0) (𝓝 u) (𝓝 (u.val 0)) :=
    ((continuous_apply 0).comp continuous_subtypeVal).tendsto u
  suffices ContinuousAt (fun f : BoundedContinuousFunction ℝ ℝ =>
      ∫ t in Set.Icc (1:ℝ) 2, f t * g (clip t)) (u.val 0) from this.tendsto.comp ht
  have hid : Tendsto id (𝓝 (u.val 0)) (𝓝 (u.val 0)) := tendsto_id
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (‖u.val 0‖+1)*‖g‖)
  · exact Eventually.of_forall fun v =>
      (v.continuous.mul (g.continuous.comp cont_clip)).aestronglyMeasurable
  · filter_upwards [hid.norm.eventually_lt_const (lt_add_one _)] with v hv
    refine ae_of_all _ fun t => ?_
    rw [norm_mul]
    exact mul_le_mul ((v.norm_coe_le_norm t).trans hv.le) (g.norm_coe_le_norm _)
      (norm_nonneg _) (by positivity)
  · exact integrable_const _
  · refine ae_of_all _ fun t => ?_
    exact ((BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hid).tendsto_at t).mul
      tendsto_const_nhds

end Averaging

/-- Continuous passage from the smooth topology to the weak topology. -/
theorem continuousLaw :
    ∃ μ : Family → Laws, Continuous μ ∧ ∀ u : Family, law (μ u) = measure u.val := by
  exact ⟨Averaging.push,Averaging.cont_push,Averaging.law_push⟩

namespace Averaging

variable {u : Jets}

def distribution (u : Jets) (x : ℝ) := (measure u).real (Set.Iic x)

lemma distribution_eq (hu : Density u) (x : ℝ) :
    distribution u x = ∫ t in Set.Iic x, u 0 t := by
  rw [distribution,measureReal_def,measure,withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (integrable hu).integrableOn
      (Eventually.of_forall hu.nonneg),ENNReal.toReal_ofReal]
  exact integral_nonneg hu.nonneg

lemma below (hu : Density u) {x : ℝ} (hx : x ≤ 1) : distribution u x = 0 := by
  rw [distribution_eq hu,integral_Iic_eq_integral_Iio]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hu.support 0 t ?_
  exact fun h => not_lt.mpr h.1 (lt_of_lt_of_le ht hx)

lemma above (hu : Density u) {x : ℝ} (hx : 2 ≤ x) : distribution u x = 1 := by
  rw [distribution_eq hu,← hu.mass]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
    hu.support 0 t (fun h => ht (h.2.trans hx))

lemma derivative (hu : Density u) (x : ℝ) :
    HasDerivAt (distribution u) (u 0 x) x := by
  have he : distribution u = fun y => ∫ t in (1:ℝ)..y, u 0 t := by
    funext y
    rw [← intervalIntegral.integral_Iic_sub_Iic (integrable hu).integrableOn
      (integrable hu).integrableOn,← distribution_eq hu,← distribution_eq hu,below hu le_rfl,
      sub_zero]
  rw [he]
  exact intervalIntegral.integral_hasDerivAt_right ((u 0).continuous.intervalIntegrable _ _)
    (u 0).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter (u 0).continuous.continuousAt

lemma smooth (hu : Density u) (hd : ContDiff ℝ ∞ (fun x => u 0 x)) :
    ContDiff ℝ ∞ (distribution u) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (derivative hu x).differentiableAt,?_⟩
  rwa [show deriv (distribution u) = fun x => u 0 x from funext fun x =>
    (derivative hu x).deriv]

lemma strict (hu : Density u) (hp : Positive u) :
    StrictMonoOn (distribution u) (Set.Icc 1 2) := by
  have h : Continuous (distribution u) := continuous_iff_continuousAt.mpr
    fun x => (derivative hu x).continuousAt
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) h.continuousOn ?_
  rw [interior_Icc]
  intro x hx
  rw [(derivative hu x).deriv]
  exact hp x hx

lemma thresholds (hu : Density u) (hp : Positive u) : Thresholds 1 (measure u) := by
  refine ⟨zero_lt_one,probability hu,by simpa using bounds hu,?_⟩
  intro b hb
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hb (by norm_num : (1:ℝ)<2))
  have hx₁ : x < b := hx'.trans_le (min_le_left _ _)
  have hx₂ : x ≤ 2 := hx'.le.trans (min_le_right _ _)
  have hl : 0 < distribution u x := (below hu le_rfl) ▸
    strict hu hp ⟨le_rfl,by norm_num⟩ ⟨hx.le,hx₂⟩ hx
  exact (ENNReal.toReal_pos_iff.mp hl).1.trans_le (measure_mono (Set.Iic_subset_Iio.mpr hx₁))

end Averaging

/-- The radial profile has the full hard core, including its boundary. -/
lemma smoothCore {u : Jets} (hu : Density u) {x : Space 1} (hx : |x 0| ≤ 1) :
    thresholdGas (measure u) x = 1 := by
  change 1 - Averaging.distribution u |x 0| = 1
  rw [Averaging.below hu hx,sub_zero]

/-- The radial profile vanishes at and beyond the upper support bound. -/
lemma smoothOutside {u : Jets} (hu : Density u) {x : Space 1} (hx : 2 ≤ |x 0|) :
    thresholdGas (measure u) x = 0 := by
  change 1 - Averaging.distribution u |x 0| = 0
  rw [Averaging.above hu hx,sub_self]

/-- Positivity makes one the minimum threshold and the Mayer function smooth. -/
theorem smoothGas {u : Jets} (hu : Density u) (hp : Positive u)
    (hd : ContDiff ℝ ∞ (fun x => u 0 x)) :
    Thresholds 1 (measure u) ∧ ContDiff ℝ ∞ (thresholdGas (measure u)) ∧
      StrictAntiOn (fun r : ℝ => thresholdGas (measure u) (fun _ => r)) (Set.Icc 1 2) := by
  refine ⟨Averaging.thresholds hu hp,?_,?_⟩
  · have hD := Averaging.smooth hu hd
    have he : ContDiff ℝ ∞ (fun x : Space 1 => x 0) :=
      contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0
    have hc : ContDiff ℝ ∞ (fun _ : Space 1 => (1:ℝ)) := contDiff_const
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    rcases lt_trichotomy (x 0) 0 with hx | hx | hx
    · refine (hc.sub (hD.comp he.neg)).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(he.continuous.tendsto x).eventually (gt_mem_nhds hx)] with y hy
      simp only [thresholdGas,abs_of_neg hy,Function.comp_apply,Averaging.distribution]
    · have h0 : |x 0| < 1 := by simp [hx]
      refine hc.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(he.continuous.abs.tendsto x).eventually (gt_mem_nhds h0)] with y hy
      exact smoothCore hu hy.le
    · refine (hc.sub (hD.comp he)).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(he.continuous.tendsto x).eventually (lt_mem_nhds hx)] with y hy
      simp only [thresholdGas,abs_of_pos hy,Function.comp_apply,Averaging.distribution]
  intro a ha b hb hab
  simp only [thresholdGas,abs_of_nonneg (zero_le_one.trans ha.1),
    abs_of_nonneg (zero_le_one.trans hb.1)]
  exact sub_lt_sub_left (Averaging.strict hu hp ha hb hab) _

end
end MayerRatios.Sector.Smooth
