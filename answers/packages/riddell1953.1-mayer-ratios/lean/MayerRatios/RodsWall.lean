module

public import MayerRatios.RodsTransfer

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped NNReal ComplexConjugate
open Concave

variable {μ : Measure Axis} [IsFiniteMeasure μ] {τ : Measure ℝ}

/-- Interlacing in determinant form for the partition functions of nearby half-lines. -/
theorem wallTurn {μ : Measure Axis} [IsFiniteMeasure μ] {τ : Measure ℝ}
    (ht : Thresholds 1 τ) (hl : Concave.IntervalLaw τ)
    {x y : ℝ} (hx : x ≤ y) (hy : y ≤ x+1) {z : ℂ} (hz : 0 < z.im) :
    Turn z (grand μ τ (some x) z) (grand μ τ (some y) z) := by
  have hx' := sumValue (μ := μ) ht hl (some x) z
  have hy' := sumValue (μ := μ) ht hl (some y) z
  have hs : ∀ᶠ m in atTop, Turn z (stepSum μ τ (some x) m z) (stepSum μ τ (some y) m z) := by
    filter_upwards [eventually_gt_atTop 0, wall_order hx hy] with m hm hw
    exact (gridTurn (μ := μ) ht hl hm hz).2 _ _ hw.1 hw.2
  have h₁ := Complex.continuous_im.continuousAt.tendsto.comp
    (((show Continuous (conj : ℂ → ℂ) from continuous_star).continuousAt.tendsto.comp hx').mul hy')
  have h₂ := Complex.continuous_im.continuousAt.tendsto.comp
    (((show Continuous (conj : ℂ → ℂ) from continuous_star).continuousAt.tendsto.comp hy').mul (hx'.const_mul z))
  exact ⟨ge_of_tendsto h₁ (hs.mono fun _ h => h.1),ge_of_tendsto h₂ (hs.mono fun _ h => h.2)⟩

end
end MayerRatios.Rods
