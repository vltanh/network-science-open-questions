module

public import MayerRatios.ShoreSceneLaw

@[expose] public section

namespace MayerRatios.Shore.Process

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ} {f h : Space d → ℝ} {t : ℝ}

def slice (f h : Space d → ℝ) (n : ℕ) (U : Scene d → ℝ) :=
  ∫ Y : Fin n → Space d, weighted f h Y * U ⟨n,Y⟩

lemma slice_series (hf : Repulsive f) (hh : Field h) (ht : 0 ≤ t)
    {U : Scene d → ℝ} (hi : Integrable U (ensemble f h t)) :
    HasSum (fun n => scale t n * slice f h n U) (∫ Y, U Y ∂ensemble f h t) := by
  change Integrable U (Measure.sum (layer f h t)) at hi
  refine (hasSum_integral_measure hi).congr_fun ?_
  intro n
  have hi' := (hi.mono_measure (Measure.le_sum (layer f h t) n)).aestronglyMeasurable
  have hm : Measurable (fun Y : Fin n → Space d => scale t n * weighted f h Y) :=
    measurable_const.mul (Fields.weighted_meas hf hh.meas n)
  rw [layer, integral_map (measurable_mk d n).aemeasurable hi',
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), slice, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with Y
  rw [ENNReal.toReal_ofReal (mul_nonneg (scale_nonneg ht n) (Fields.weighted_nonneg hf hh Y)),
    smul_eq_mul, mul_assoc]

lemma slice_measurable (hf : Repulsive f) (hh : Field h)
    {X : Type} [MeasurableSpace X] {U : X → Scene d → ℝ}
    (hu : Measurable (Function.uncurry U)) (n : ℕ) :
    Measurable (fun x => slice f h n (U x)) := by
  have hm : Measurable (fun p : X × (Fin n → Space d) =>
      weighted f h p.2 * U p.1 ⟨n,p.2⟩) :=
    ((Fields.weighted_meas hf hh.meas n).comp measurable_snd).mul
      (hu.comp (measurable_fst.prodMk ((measurable_mk d n).comp measurable_snd)))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

variable {M : ℝ} {U : Scene d → ℝ}

lemma observable_int (hf : Repulsive f) (hh : Field h) (ht : 0 ≤ t)
    (hu : Measurable U) (hb : ∀ Y, |U Y| ≤ M) : Integrable U (ensemble f h t) := by
  let := total_finite hf hh ht
  exact (integrable_const M).mono' hu.aestronglyMeasurable
    (Eventually.of_forall fun Y => by rw [Real.norm_eq_abs]; exact hb Y)

lemma slice_int (hf : Repulsive f) (hh : Field h) (hu : Measurable U)
    (hb : ∀ Y, |U Y| ≤ M) (n : ℕ) :
    Integrable (fun Y : Fin n → Space d => weighted f h Y * U ⟨n,Y⟩) volume := by
  refine (Fields.weighted_int hf hh n).mul_bdd (c := M)
    (hu.comp (measurable_mk d n)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; apply hb

lemma slice_bound (hf : Repulsive f) (hh : Field h)
    (hb : ∀ Y, |U Y| ≤ M) (n : ℕ) :
    |slice f h n U| ≤ (∫ x, h x)^n * M := by
  rw [slice, ← Real.norm_eq_abs, ← Fields.ideal_mass, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((Fields.ideal_int hh n).mul_const M) ?_
  filter_upwards with Y
  rw [norm_mul, Real.norm_of_nonneg (Fields.weighted_nonneg hf hh Y), Real.norm_eq_abs]
  apply mul_le_mul _ (hb _) (abs_nonneg _) (prod_nonneg fun _ _ => hh.nonneg _)
  exact mul_le_of_le_one_right (prod_nonneg fun _ _ => hh.nonneg _)
    (Canon.boltzmann_range hf Y).2

end
end MayerRatios.Shore.Process
