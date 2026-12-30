module

public import MayerRatios.SectorDefs

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace UniformIntegral

variable {A : Type} [TopologicalSpace A] [CompactSpace A] {f : ℂ × A → ℂ}

lemma uniform (hf : Continuous f) (s : ℂ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝 s, ∀ a : A, ‖f (z,a) - f (s,a)‖ ≤ ε := by
  have h : ∀ᶠ z in 𝓝 s, ∀ a ∈ (Set.univ : Set A), ‖f (z,a) - f (s,a)‖ ≤ ε := by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun z a => ‖f (z,a) - f (s,a)‖ ≤ ε) ?_
    intro a _
    have hc : Continuous (fun p : ℂ × A => ‖f p - f (s,p.2)‖) := by fun_prop
    exact (hc.tendsto (s,a)).eventually (ge_mem_nhds (by simpa))
  simpa only [Set.mem_univ,forall_true_left] using h

lemma average [MeasurableSpace A] [OpensMeasurableSpace A] (hf : Continuous f) :
    Continuous (fun p : ProbabilityMeasure A × ℂ =>
      ∫ a, f (p.2,a) ∂(p.1 : Measure A)) := by
  have hc (s : ℂ) : Continuous (fun a => f (s,a)) := by fun_prop
  have hi (s : ℂ) (μ : ProbabilityMeasure A) :
      Integrable (fun a => f (s,a)) (μ : Measure A) :=
    (hc s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [continuous_iff_continuousAt]
  intro p
  let g : C(A, ℂ) := ⟨fun a => f (p.2,a),hc p.2⟩
  have hw : Tendsto (fun q : ProbabilityMeasure A × ℂ =>
      ∫ a, f (p.2,a) ∂(q.1 : Measure A)) (𝓝 p) (𝓝 (∫ a, f (p.2,a) ∂(p.1 : Measure A))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
      (continuous_fst.tendsto p) ((ContinuousMap.equivBoundedOfCompact A ℂ) g)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp := half_pos he
  filter_upwards [Metric.tendsto_nhds.mp hw _ hp,
    (continuous_snd.tendsto p).eventually (uniform hf p.2 hp)] with q hq hu
  have hb : dist (∫ a, f (q.2,a) ∂(q.1 : Measure A)) (∫ a, f (p.2,a) ∂(q.1 : Measure A)) ≤
      ε/2 := by
    rw [dist_eq_norm,← integral_sub (hi _ _) (hi _ _)]
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := (q.1 : Measure A)) (f := fun a => f (q.2,a) - f (p.2,a)) (.of_forall hu)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hb hq).trans_eq (add_halves ε))

end UniformIntegral

/-- Joint continuity in the weak threshold law and the complex transform argument. -/
lemma continuous_kernel : Continuous (fun p : Laws × ℂ => kernel (law p.1) p.2) := by
  have he (p : Laws × ℂ) : kernel (law p.1) p.2 =
      ∫ t, Complex.exp ((t.val:ℂ)*(-p.2)) ∂(p.1 : Measure (Set.Icc (1:ℝ) 2)) := by
    unfold kernel Threshold.F law
    exact integral_map measurable_subtypeVal.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))
  simp_rw [he]
  exact UniformIntegral.average (f := fun q : ℂ × Set.Icc (1:ℝ) 2 => Complex.exp ((q.2.val:ℂ)*(-q.1)))
    (by fun_prop)

end
end MayerRatios.Sector
