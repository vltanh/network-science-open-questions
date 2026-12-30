module

public import MayerRatios.InitialTriple

@[expose] public section

namespace MayerRatios.Tree

open MeasureTheory Filter Finset
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ}

private abbrev positionLaw (f : Space d → ℝ) : Measure (Space d) :=
  volume.withDensity (fun u => ENNReal.ofReal (f u / mass f))

private abbrev priorityLaw : Measure ℝ := volume.restrict (Set.Icc (0:ℝ) 1)

private lemma priority_prob : IsProbabilityMeasure priorityLaw := by
  simp [priorityLaw,isProbabilityMeasure_iff,Real.volume_Icc]

private lemma position_prob (hf : Repulsive f) : IsProbabilityMeasure (positionLaw f) := by
  have hp : 0 < mass f := hf.pos
  rw [isProbabilityMeasure_iff,positionLaw,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal (hf.integrable.div_const _)
      (Eventually.of_forall fun u => div_nonneg (hf.nonneg _) hp.le),integral_div]
  rw [show ∫ u, f u = mass f from rfl,div_self hp.ne',ENNReal.ofReal_one]

private lemma priority_distinct (hf : Repulsive f) :
    ∀ᵐ z ∂sample (Fin 2) f, (z 0).2 ≠ (z 1).2 := by
  have := position_prob hf
  have := priority_prob
  have := draw_prob hf
  have hs : MeasurePreserving (fun z : Draw d => z.2) (draw f) priorityLaw :=
    measurePreserving_snd (μ := positionLaw f)
  have h := (hs.prod hs).comp (measurePreserving_finTwoArrow (draw f))
  have hd : ∀ᵐ z ∂priorityLaw.prod priorityLaw, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ => z.1 ≠ z.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact Eventually.of_forall fun u => by
      change ∀ᵐ y ∂priorityLaw, u ≠ y
      rw [ae_iff]
      simp [Set.ofPred_eq_eq_singleton']
  exact h.quasiMeasurePreserving.ae hd

private lemma difference_integral (hf : Repulsive f) :
    (∫ z, f ((z 0).1 - (z 1).1) ∂sample (Fin 2) f) =
      (∫ z, triangleDensity f z ∂volume.prod volume) / mass f ^ 2 := by
  have hp : 0 < mass f := hf.pos
  have := position_prob hf
  have := priority_prob
  have := draw_prob hf
  have hs : MeasurePreserving (fun z : Draw d => z.1) (draw f) (positionLaw f) :=
    measurePreserving_fst (ν := priorityLaw)
  have h := (hs.prod hs).comp (measurePreserving_finTwoArrow (draw f))
  have hm : Measurable (fun w : Space d × Space d => f (w.1 - w.2)) :=
    hf.meas.comp (measurable_fst.sub measurable_snd)
  have hw : Measurable (fun u => ENNReal.ofReal (f u / mass f)) :=
    (hf.meas.div_const _).ennreal_ofReal
  calc
    _ = ∫ w, f (w.1 - w.2) ∂(positionLaw f).prod (positionLaw f) := by
      rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
      rfl
    _ = _ := by
      erw [positionLaw,prod_withDensity hw hw, integral_withDensity_eq_integral_toReal_smul
        ((hw.comp measurable_fst).mul (hw.comp measurable_snd))
        (Eventually.of_forall fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ENNReal.ofReal_lt_top),← integral_div]
      apply integral_congr_ae
      refine Eventually.of_forall fun z => ?_
      simp only [Pi.mul_apply,Function.comp_apply,ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (div_nonneg (hf.nonneg _) hp.le),smul_eq_mul,triangleDensity]
      ring

/-- The rooted tree whose edges all meet the root. -/
def rootStar (ι : Type) : Tree ι where
  parent _ := none
  depth _ := 1
  step _ := rfl

private lemma star_pair_weight (hf : Repulsive f) :
    (rootStar (Fin 2)).weight f =ᵐ[sample (Fin 2) f]
      fun z => 1 - f ((z 0).1 - (z 1).1) := by
  filter_upwards [priority_distinct hf] with z hz
  have q : f ((z 1).1 - (z 0).1) = f ((z 0).1 - (z 1).1) := by rw [← neg_sub,hf.even]
  have hp (j : Fin 2) : (rootStar (Fin 2)).point z (some j) = (z j).1 := by
    rw [point_step,show (rootStar (Fin 2)).parent j = none from rfl,point_none,zero_add]
  simp only [weight, Fin.prod_univ_two,pair,hp,q]
  rcases hz.lt_or_gt with h|h <;> simp [rootStar,h.ne,h.ne',h,not_lt.mpr h.le]

/-- The only optional factor of the two-edge star tests its siblings. -/
lemma star_pair_integral (hf : Repulsive f) :
    (rootStar (Fin 2)).integralWeight f =
      1 - (∫ z, triangleDensity f z ∂volume.prod volume) / mass f ^ 2 := by
  have := sample_prob (Fin 2) hf
  have h : Integrable (fun z : Fin 2 → Draw d => f ((z 0).1 - (z 1).1)) (sample (Fin 2) f) := by
    refine Integrable.of_bound (hf.meas.comp
      ((measurable_pi_apply 0).fst.sub (measurable_pi_apply 1).fst)).aestronglyMeasurable 1
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (hf.nonneg _)]
    exact hf.le_one _
  rw [integralWeight, integral_congr_ae (star_pair_weight hf),integral_sub (integrable_const _) h,
    difference_integral hf]
  simp

lemma star_pair_lower (i : Fin d) (hf : Repulsive f) :
    1/4 ≤ (rootStar (Fin 2)).integralWeight f := by
  have hp : 0 < mass f := hf.pos
  have he : (∫ z, triangleDensity f z ∂volume.prod volume) / mass f ^ 2 ≤ 3/4 := by
    rw [div_le_iff₀ (pow_pos hp 2)]
    linarith [triangle_integral_le i hf]
  rw [star_pair_integral hf]
  linarith

end
end MayerRatios.Tree
