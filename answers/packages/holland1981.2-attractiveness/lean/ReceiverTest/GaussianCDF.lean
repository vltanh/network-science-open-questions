module

public import ReceiverTest.Kolmogorov
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical
noncomputable section

namespace ReceiverTest

lemma normal_unit : unitValued normalCDF :=
  unit_probability (gaussianReal 0 1) Set.Iic

lemma normal_symm (x : ℝ) : normalCDF (-x) = 1 - normalCDF x := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    simp only [gaussianReal_map_neg,neg_zero]
  unfold normalCDF
  rw [← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic, measureReal_congr Ioi_ae_eq_Ici]
  conv_lhs => rw [← h,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iic]
  rw [measureReal_def]
  simp [Set.preimage,Set.Ici]

lemma normal_zero : normalCDF 0 = 1/2 := by
  have h := normal_symm 0
  rw [neg_zero] at h
  linarith

lemma normal_deriv (x : ℝ) :
    HasDerivAt normalCDF ((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(x^2)/2)) x := by
  let f := gaussianPDFReal 0 1
  have hc : Continuous f := by unfold f gaussianPDFReal; fun_prop
  have hi : Integrable f := integrable_gaussianPDFReal 0 1
  have h (t : ℝ) : normalCDF t = ∫ y in Set.Iic t, f y := by
    rw [normalCDF,measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (fun y => gaussianPDFReal_nonneg _ _ y))]
  have hw : normalCDF = fun t => (∫ y in (0:ℝ)..t, f y) + normalCDF 0 := by
    funext t
    rw [h t,h 0,← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn]
    ring
  have hd := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := x)
    (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [hw]
  simpa only [f,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero] using hd.add_const (normalCDF 0)

lemma normal_cont : Continuous normalCDF :=
  continuous_iff_continuousAt.mpr fun x => (normal_deriv x).continuousAt

lemma normal_strict : StrictMono normalCDF :=
  strictMono_of_hasDerivAt_pos normal_deriv (fun _ => by positivity)

lemma normal_limits : Tendsto normalCDF atBot (𝓝 0) ∧ Tendsto normalCDF atTop (𝓝 1) := by
  have h : normalCDF = cdf (gaussianReal 0 1) := funext fun t => (cdf_eq_real _ _).symm
  rw [h]
  exact ⟨tendsto_cdf_atBot _,tendsto_cdf_atTop _⟩

lemma gaussian_cdf (v : ℝ) (hv : 0 < v) (x : ℝ) :
    (gaussianReal 0 v.toNNReal).real (Set.Iic x) = normalCDF (x/Real.sqrt v) := by
  have hp : 0 < Real.sqrt v := by positivity
  have he : (gaussianReal 0 1).map (fun y => Real.sqrt v * y) = gaussianReal 0 v.toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    ext
    simp only [NNReal.coe_mk,Real.sq_sqrt hv.le, Real.coe_toNNReal _ hv.le]
  rw [← he,measureReal_def,Measure.map_apply (by fun_prop) measurableSet_Iic,
    normalCDF,measureReal_def]
  congr 2
  ext y
  exact (show Real.sqrt v * y ≤ x ↔ y ≤ x/Real.sqrt v by rw [le_div_iff₀ hp,mul_comm])

lemma kol_normal_of_pointwise {F : ℕ → ℝ → ℝ} {v : ℝ} (hv : 0 < v)
    (hu : ∀ n, unitValued (F n)) (hm : ∀ n, Monotone (F n))
    (hp : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (normalCDF (t/Real.sqrt v)))) :
    Tendsto (fun n => kolmogorov (F n) (fun t => normalCDF (t/Real.sqrt v))) atTop (𝓝 0) := by
  have h : 0 < Real.sqrt v := by positivity
  refine kol_of_pointwise hu (fun _ => normal_unit _) hm
    (fun _ _ hxy => normal_strict.monotone (div_le_div_of_nonneg_right hxy h.le))
    (normal_cont.comp (continuous_id.div_const _)) ?_ ?_ hp
  · exact normal_limits.1.comp (tendsto_id.atBot_div_const h)
  · exact normal_limits.2.comp (tendsto_id.atTop_div_const h)

end ReceiverTest
