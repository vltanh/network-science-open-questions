module

public import MayerRatios.Rods

@[expose] public section

namespace MayerRatios.Soft

open Finset Filter Topology MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {ι : Type} {a : ℝ}

lemma scaled (hf : Repulsive f) (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    Repulsive (fun x => a * f x) := by
  refine ⟨measurable_const.mul hf.meas,hf.integrable.const_mul a,
    fun x => mul_nonneg ha.1.le (hf.nonneg x),fun x => ?_,fun x => ?_,?_⟩
  · exact (mul_le_of_le_one_left (hf.nonneg _) ha.2).trans (hf.le_one _)
  · rw [hf.even]
  · rw [integral_const_mul]
    exact mul_pos ha.1 hf.pos

/-- Scaling the interaction by a positive constant preserves the displacement law. -/
lemma draw_scaled (f : Space d → ℝ) (ha : 0 < a) :
    draw (fun x => a * f x) = draw f := by
  unfold draw mass
  simp only [integral_const_mul,mul_div_mul_left _ _ ha.ne']

lemma pair_continuous (t : Tree ι) (z : ι → Draw d) (i j : ι) :
    Continuous (fun a : ℝ => t.pair (fun x => a * f x) z i j) := by
  unfold pair
  split
  · exact continuous_const
  split
  · exact continuous_const.sub (continuous_id.mul continuous_const)
  · exact continuous_const

variable [Fintype ι]

lemma weight_continuous (t : Tree ι) (z : ι → Draw d) :
    Continuous (fun a : ℝ => t.weight (fun x => a * f x) z) := by
  exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
    pair_continuous t z i j

lemma injective_priority (hf : Repulsive f) :
    ∀ᵐ z ∂sample ι f, Function.Injective (fun i => (z i).2) := by
  let μ := volume.withDensity (fun x => ENNReal.ofReal (f x / mass f))
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_withDensity_ofReal (hf.integrable.div_const _).hasFiniteIntegral
  have h := measurePreserving_arrowProdEquivProdArrow (Space d) ℝ ι
    (fun _ => μ) (fun _ => volume.restrict (Set.Icc 0 1))
  exact h.quasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd.ae (prioritiesInjective ι))

lemma zero_integral (hf : Repulsive f) (t : Tree ι) :
    (∫ z, t.weight (fun x => 0 * f x) z ∂sample ι f) = 1 := by
  have := sample_prob ι hf
  suffices he : t.weight (fun x => 0 * f x) =ᵐ[sample ι f] (fun _ => 1) by
    rw [integral_congr_ae he]
    simp
  filter_upwards [injective_priority hf] with z hz
  refine prod_eq_one fun i _ => prod_eq_one fun j _ => ?_
  have h : ¬ (i ≠ j ∧ t.depth i = t.depth j ∧ (z i).2 = (z j).2) :=
    fun h => h.1 (hz h.2.2)
  simp [Tree.pair,h]

/-- The amplitudes approach a from within the physical range. All tree
integrals use the same probability space, including the limit at zero. -/
lemma integral_limit (hf : Repulsive f) (t : Tree ι) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hl : l ≤ 𝓝 a) (he : ∀ᶠ b in l, b ∈ Set.Ioc (0:ℝ) 1) :
    Tendsto (fun b => t.integralWeight (fun x => b * f x)) l
      (𝓝 (∫ z, t.weight (fun x => a * f x) z ∂sample ι f)) := by
  have := sample_prob ι hf
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := fun b : ℝ => t.weight (fun x => b * f x))
    (f := t.weight (fun x => a * f x))
    (μ := sample ι f) (l := l) (fun _ => 1)
    (he.mono fun _ hb => (t.weight_meas (scaled hf hb)).aestronglyMeasurable)
    (he.mono fun _ hb => .of_forall fun z => by
      obtain ⟨h₁,h₂⟩ := t.weight_range (scaled hf hb) z
      rw [Real.norm_of_nonneg h₁]
      exact h₂)
    (integrable_const _)
    (.of_forall fun z => (weight_continuous t z).continuousAt.tendsto.mono_left hl)
  refine h.congr' (he.mono fun b hb => ?_)
  simp only [Tree.integralWeight,sample,draw_scaled f hb.1]

end
end MayerRatios.Soft
