module

public import MayerRatios.FocalLocal
public import MayerRatios.FocalScale

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

theorem simple_tilt : ∀ᶠ L : ℝ in atTop,
    ∃ v : ℂ, deriv (tilt L) (focus L v) = 0 ∧ deriv (deriv (tilt L)) (focus L v) ≠ 0 ∧
      ∀ t ∈ segment ℝ (0:ℂ) v, (tilt L (focus L t)).im < 0 ∧
        (L:ℂ) + focus L t ≠ 0 := by sorry

theorem map_critical {L : ℝ} {w : ℂ} (hL : 2 < L)
    (hx : (L:ℂ) + w ≠ 0) (hn : tilt L w ≠ 0)
    (h : deriv (tilt L) w = 0) (hd : deriv (deriv (tilt L)) w ≠ 0) :
    deriv (change (opening L)) (point L w) = 0 ∧
      deriv (deriv (change (opening L))) (point L w) ≠ 0 := by sorry

end
end MayerRatios.Focal
