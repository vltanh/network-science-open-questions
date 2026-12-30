module

public import MayerRatios.RodsLimitProducts
public import MayerRatios.RodsStepBounds

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The threshold probabilities of the grid cells sum to one, including the endpoint cell. -/
theorem gridMass {τ : Measure ℝ} (ht : Thresholds 1 τ) {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ range (m+1), Concave.Mesh.weight τ 0 m i = 1 := by
  have := ht.law
  simpa [Measure.real] using (Approx.sample_integral ht hm (fun _ => 1)).symm

/-- Grid coefficients are bounded by ideal-gas coefficients and converge up to either wall. -/
theorem coefficientLimit {μ : Measure Axis} [IsFiniteMeasure μ]
    {τ : Measure ℝ} (ht : Thresholds 1 τ) (hl : Concave.IntervalLaw τ)
    (s : Option ℝ) (r : ℕ) :
    let A := fun m => discrete μ m (Concave.Mesh.weight τ 0 m) (point m) (cutoff m s) r
    Tendsto A atTop (𝓝 (coefficient μ τ s r)) ∧
    ∀ m > 0, 0 ≤ A m ∧ A m ≤ μ.real Set.univ ^ r / r.factorial := by
  constructor
  · unfold discrete coefficient
    apply Tendsto.div_const
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun m =>
        (Grid.measurable_prefix m _ (Approx.point_measurable m) _).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with m hm
      filter_upwards with X
      have h := Grid.prefix_range (Concave.Mesh.weights hl 0 hm) (gridMass ht hm)
        (cutoff m s) (point m ∘ X)
      exact (Real.norm_of_nonneg h.1).le.trans h.2
    · exact integrable_const _
    · filter_upwards with X
      by_cases h : ∀ i, before s (X i) <;> simpa only [h] using Approx.prefix_limit ht s X
  · intro m hm
    exact Grid.discrete_range (Concave.Mesh.weights hl 0 hm) (gridMass ht hm)
      (Approx.point_measurable m) (cutoff m s) r

end
end MayerRatios.Rods
