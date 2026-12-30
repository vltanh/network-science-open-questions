module

public import MayerRatios.ConcaveDefs

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Set

lemma shiftedCell (f : ℝ → ℝ) (a : ℝ) {h : ℝ} (hh : 0 < h) :
    (∫ x in Ico (a+h) (a+2*h), f x) = ∫ x in Ico a (a+h), f (x+h) := by
  rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show a+h ≤ a+2*h by linarith),
    ← intervalIntegral.integral_of_le (show a ≤ a+h by linarith),
    intervalIntegral.integral_comp_add_right,show a+h+h = a+2*h by ring]

/-- Log-concave densities give log-concave interval masses. -/
theorem densityLaw {f : ℝ → ℝ} (hi : Integrable f) (hn : ∀ t, 0 ≤ f t)
    (hc : ∀ u v h : ℝ, u ≤ v → 0 < h → f u * f (v+h) ≤ f (u+h) * f v) :
    IntervalLaw (volume.withDensity (fun t => ENNReal.ofReal (f t))) := by
  intro u v h huv hh
  have hm (a b : ℝ) :
      (volume.withDensity (fun t => ENNReal.ofReal (f t))).real (Ico a b) =
        ∫ t in Ico a b, f t := by
    rw [measureReal_def,withDensity_apply _ measurableSet_Ico,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hi.integrableOn.aestronglyMeasurable]
  have hs : Integrable (fun t => f (t+h)) :=
    ((measurePreserving_add_right volume h).integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [hm,hm,hm,hm,shiftedCell f v hh,shiftedCell f u hh,
    ← integral_mul_const,← integral_mul_const]
  apply setIntegral_mono_on (hi.mul_const _).integrableOn
    (hs.mul_const _).integrableOn measurableSet_Ico
  intro x hx
  rw [← integral_const_mul,← integral_const_mul]
  exact setIntegral_mono_on (hs.const_mul _).integrableOn (hi.const_mul _).integrableOn
    measurableSet_Ico fun t ht => hc _ _ _ (hx.2.le.trans (huv.trans ht.1)) hh

end
end MayerRatios.Concave
