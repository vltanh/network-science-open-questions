module

public import Entrance.DyadicPaths

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

open ProbabilityTheory.BrownianReal Entrance.Wiener.Dyadic

theorem snap_limit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℝ≥0 → Ω → ℝ} (h : IsPreBrownianReal X μ) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X (snap n t) ω) atTop (𝓝 (X t ω)) := by
  have hg := eventually_fine h (fun _ _ => t) (fun n _ => snap n t) 1
    (fun n _ => snap_dist n t)
  filter_upwards [hg] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hω, error_limit.eventually (gt_mem_nhds hε)] with n hn he
  rw [dist_comm]
  exact (hn 0 (by positivity)).trans_lt he

theorem extension_measurable {Ω : Type} [MeasurableSpace Ω]
    (f : Ω → ℝ≥0 → ℝ) (hm : Measurable f) (hg : ∀ ω, Dyadic.Good (f ω)) :
    Measurable (fun ω (t : ℝ) => extension (f ω) t.toNNReal) := by
  apply Measurable.of_eval
  intro t
  let seq (n : ℕ) (ω : Ω) := f ω (snap n t.toNNReal)
  have hs : ∀ n, Measurable (seq n) := fun _ => hm.eval
  have ht : Tendsto seq atTop (𝓝 (fun ω => extension (f ω) t.toNNReal)) :=
    tendsto_pi_nhds.mpr fun ω => extension_limit (hg ω) t.toNNReal
  exact measurable_of_tendsto_metrizable hs ht

/-- A standard Brownian motion on nonnegative times with a measurable continuous
extension to the real line. See `lem:exists`. -/
theorem existsWiener :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (B : Ω → ℝ → ℝ), Measurable B ∧ (∀ ω, Continuous (B ω)) ∧
      ProbabilityTheory.IsPreBrownianReal (fun u ω => B ω u) μ := by
  let Ω := ℝ≥0 → ℝ
  let μ : Measure Ω := projectiveLimit (α := fun _ : ℝ≥0 => ℝ) projectiveFamily
    isProjectiveMeasureFamily_projectiveFamily
  have : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have h : IsPreBrownianReal (fun t (ω : Ω) => ω t) μ := by
    constructor
    intro I
    exact ⟨I.measurable_restrict.aemeasurable,
      isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩
  obtain ⟨N,hN,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp (ae_good h))
  let clean (ω : Ω) := if ω ∈ N then (fun _ : ℝ≥0 => (0:ℝ)) else ω
  have hg (ω : Ω) : Good (clean ω) := by
    by_cases hω : ω ∈ N
    · simp only [clean, ite_eq_left hω, Dyadic.Good, dist_self]
      exact fun _ => Eventually.of_forall fun _ _ _ => by unfold error; positivity
    · rw [show clean ω = ω from ite_eq_right hω]
      exact of_not_not fun hn => hω (hN hn)
  let B (ω : Ω) (t : ℝ) := extension (clean ω) t.toNNReal
  refine ⟨Ω,inferInstance,μ,inferInstance,B,?_,?_,?_⟩
  · have hclean : Measurable clean :=
      Measurable.ite (p := fun ω => ω ∈ N) hm measurable_const measurable_id
    exact extension_measurable clean hclean hg
  · exact fun ω => (extension_continuous (hg ω)).comp continuous_real_toNNReal
  · refine h.congr fun t => ?_
    have hN' : ∀ᵐ ω ∂μ, ω ∉ N := by simpa [ae_iff] using h0
    filter_upwards [hN',snap_limit h t] with ω hω ht
    change ω t = extension (clean ω) (t:ℝ).toNNReal
    rw [Real.toNNReal_coe, show clean ω = ω from ite_eq_right hω]
    exact ht.limUnder_eq.symm

end Wiener
end Entrance
