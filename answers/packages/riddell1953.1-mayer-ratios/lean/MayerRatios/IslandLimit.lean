module

public import MayerRatios.IslandDefs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace MayerRatios.Rods.Islands

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Approximation

/-- Linear dilation dominates the quadratic fluctuation in the marks. -/
lemma gap (a b : ℝ) :
    Tendsto (fun m => |a + u m * (a + u m*b)|) atTop (𝓝[≥] |a|) := by
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : Tendsto (fun m => a + u m*b) atTop (𝓝 a) := by
    simpa using (hu.mul_const b).const_add a
  have hp (m : ℕ) : 0 ≤ u m := by unfold u; positivity
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using ((hu.mul hb).const_add a).abs
  rcases lt_trichotomy a 0 with ha|ha|ha
  · filter_upwards [hb.eventually_lt_const ha] with m hm
    rw [Set.mem_Ici,abs_of_neg ha]
    exact (neg_le_neg (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (hp m) hm.le))).trans (neg_le_abs _)
  · exact Eventually.of_forall fun m => by rw [Set.mem_Ici,ha,abs_zero]; exact abs_nonneg _
  · filter_upwards [hb.eventually_const_lt ha] with m hm
    rw [Set.mem_Ici,abs_of_pos ha]
    exact (le_add_of_nonneg_right (mul_nonneg (hp m) hm.le)).trans (le_abs_self _)

lemma distance (x y : Label) :
    Tendsto (fun m => |spread m x 0 - spread m y 0|) atTop (𝓝[≥] |base x 0 - base y 0|) := by
  refine (gap (base x 0 - base y 0) (x.1.2*x.2 - y.1.2*y.2)).congr ?_
  intro m
  dsimp only [spread,base]
  congr 1
  ring

variable {τ : Measure ℝ}

/-- Closed half-lines include a possible atom at the limiting gap. -/
lemma closed_limit (ht : Thresholds 1 τ) {a : ℝ} {f : ℕ → ℝ}
    (h : Tendsto f atTop (𝓝[≥] a)) :
    Tendsto (fun m => allowed τ (f m)) atTop (𝓝 (allowed τ a)) := by
  have := ht.law
  let g := fun r : ℝ => (Set.Iic r).indicator (fun _ => (1:ℝ))
  have he (r : ℝ) : allowed τ r = ∫ t, g r t ∂τ := by
    unfold g
    rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  obtain ⟨h₁,h₂⟩ := tendsto_nhdsWithin_iff.mp h
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun _ =>
      (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
  · refine Eventually.of_forall fun m => ae_of_all _ fun t => ?_
    by_cases ht : t ≤ f m <;> simp [g,ht]
  · exact integrable_const _
  refine ae_of_all _ fun t => tendsto_const_nhds.congr' ?_
  rcases le_or_gt t a with ht|ht
  · filter_upwards [h₂] with m hm
    simp [g,ht,ht.trans hm]
  · filter_upwards [h₁.eventually_lt_const ht] with m hm
    simp [g,ht.not_ge,hm.not_ge]

lemma pair (ht : Thresholds 1 τ) (x y : Label) :
    Tendsto (fun m => 1 - thresholdGas τ (spread m x - spread m y))
      atTop (𝓝 (1 - thresholdGas τ (base x - base y))) := by
  simpa only [allowed,thresholdGas,Pi.sub_apply,sub_sub_cancel] using
    closed_limit ht (distance x y)

variable {n : ℕ}

lemma product (ht : Thresholds 1 τ) (X : Fin n → Label) :
    Tendsto (fun m => boltzmann (thresholdGas τ) (spread m ∘ X)) atTop
      (𝓝 (boltzmann (thresholdGas τ) (base ∘ X))) := by
  unfold boltzmann
  exact tendsto_finsetProd _ fun e _ => pair ht (X e.out.1) (X e.out.2)

lemma measurable (ht : Thresholds 1 τ) :
    Measurable (boltzmann (ι := Fin n) (thresholdGas τ)) := by
  have := ht.law
  have hg : Monotone (allowed τ) :=
    fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.mpr h)
  have hf : Measurable (thresholdGas τ) :=
    measurable_const.sub (hg.measurable.comp (continuous_abs.measurable.comp
      (measurable_pi_apply 0)))
  exact Finset.measurable_prod _ fun _ _ =>
    measurable_const.sub (hf.comp ((measurable_pi_apply _).sub (measurable_pi_apply _)))

lemma bounded (ht : Thresholds 1 τ) (X : Fin n → Axis) :
    ‖boltzmann (thresholdGas τ) X‖ ≤ 1 := by
  have := ht.law
  simp only [boltzmann,thresholdGas,sub_sub_cancel]
  rw [Real.norm_of_nonneg (prod_nonneg fun _ _ => measureReal_nonneg)]
  exact prod_le_one₀ (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)

lemma sample_measurable {f : Label → Axis} (hf : Measurable f) :
    Measurable (fun X : Fin n → Label => f ∘ X) :=
  Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)

lemma pull (ht : Thresholds 1 τ) (ν : Measure Label) [IsFiniteMeasure ν]
    {f : Label → Axis} (hf : Measurable f) (n : ℕ) :
    coefficient (ν.map f) τ none n =
      (∫ X : Fin n → Label, boltzmann (thresholdGas τ) (f ∘ X) ∂Measure.pi (fun _ => ν)) /
        n.factorial := by
  simp only [coefficient,before,implies_true,ite_true]
  have he : (Measure.pi (fun _ : Fin n => ν)).map (fun X => f ∘ X) =
      Measure.pi (fun _ => ν.map f) :=
    Measure.pi_map_pi (f := fun _ => f) (μ := fun _ => ν) (fun _ => hf.aemeasurable)
  rw [← he,integral_map (sample_measurable hf).aemeasurable (measurable ht).aestronglyMeasurable]

end Approximation

/-- Dilating the centres before spreading the marks preserves jumps of the gap law. -/
theorem markLimit {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (ν : Measure Label) [IsFiniteMeasure ν] (n : ℕ) :
    Tendsto (fun m => coefficient (ν.map (spread m)) τ none n) atTop
      (𝓝 (coefficient (ν.map base) τ none n)) := by
  have hs (m : ℕ) : Measurable (spread m) := by
    unfold spread
    fun_prop
  have hb : Measurable base := by
    unfold base
    fun_prop
  simp_rw [Approximation.pull ht ν hb,fun m => Approximation.pull ht ν (hs m)]
  apply Tendsto.div_const
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun m =>
      ((Approximation.measurable ht).comp
        (Approximation.sample_measurable (hs m))).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => ae_of_all _ fun _ => Approximation.bounded ht _
  · exact integrable_const _
  · exact ae_of_all _ (Approximation.product ht)

end
end MayerRatios.Rods.Islands
