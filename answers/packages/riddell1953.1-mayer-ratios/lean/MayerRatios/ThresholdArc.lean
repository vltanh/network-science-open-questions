module

public import MayerRatios.ThresholdArcValues

@[expose] public section

namespace MayerRatios.Threshold

open Filter Topology MeasureTheory Curve
open scoped Classical
noncomputable section

/-- The curve of positive real values of the quotient. -/
theorem thresholdArc {a : ℝ} {τ : Measure ℝ} (ht : Thresholds a τ)
    (hd : ∀ s, HasDerivAt (F τ) (dF τ s) s) :
    ∃ u D : ℝ → ℝ, Arc a (F τ) u D := by
  obtain ⟨u, h₀, hu, hc, he⟩ := arc_u ht hd
  have hu' : ∀ y ∈ Set.Ioo 0 (Real.pi / a), angle a τ (u y) y = 0 :=
    fun y hy => hu y (Set.Ioo_subset_Ico_self hy)
  have hv : ContinuousOn (value a τ u) (Set.Icc 0 (Real.pi / a)) := by
    intro y hy
    rcases hy.2.eq_or_lt with h | h
    · subst y
      exact value_endpoint ht h₀ hu he
    exact value_cont ht hd h₀ hc ⟨hy.1, h⟩
  exact ⟨u, value a τ u, h₀, hc, fun _ hy => (interior_arc ht hd hu' hy).1, he,
    horizontal_bound hc he, hv, value_anti ht hd hu' hv, value_last a τ u,
    fun _ hy => value_eq ht h₀ hu hy⟩

end
end MayerRatios.Threshold
