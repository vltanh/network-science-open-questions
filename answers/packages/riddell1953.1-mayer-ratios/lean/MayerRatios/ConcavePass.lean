module

public import MayerRatios.ConcavePassWave

@[expose] public section

namespace MayerRatios.Concave

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Passing the comparison to tilted laws by a partition into equal cells. -/
theorem continuousWave (hg : GridComparison) {τ : Measure ℝ} (ht : Thresholds 1 τ)
    (hl : IntervalLaw τ) (x y v : ℝ) (hy : 0 < y) (hp : y < Real.pi) (hv : y ≤ v) :
    ‖Threshold.F τ (-((x:ℂ) + (v:ℂ)*Complex.I))‖ ≤
    ‖Threshold.F τ (-((x:ℂ) + (y:ℂ)*Complex.I))‖ := by
  refine le_of_tendsto_of_tendsto (Mesh.wave_limit ht x v) (Mesh.wave_limit ht x y) ?_
  filter_upwards [eventually_gt_atTop 0, (Mesh.mesh_limit v).eventually_lt_const Real.pi_pos,
    (Mesh.mesh_limit y).eventually_lt_const (sub_pos.mpr hp)] with n hn hv' hy'
  refine hg (n+1) _ (Mesh.weights hl x hn) _ _ (by positivity) ?_
    (div_le_div_of_nonneg_right hv (by positivity)) hv'.le
  rw [Nat.cast_add_one, add_mul, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0), one_mul]
  linarith

end
end MayerRatios.Concave
