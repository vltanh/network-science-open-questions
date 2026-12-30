module

public import MayerRatios.FocalDefs

@[expose] public section

namespace MayerRatios.Focal

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft Slit Complex Metric

variable {F : ℝ → ℂ → ℂ} {G : ℂ → ℂ}

theorem Converges.derivative (h : Converges F G) :
    Converges (fun L => deriv (F L)) (deriv G) := by sorry

theorem expansion_converges :
    Converges (fun L w => (L:ℂ) * (tilt L w - leading w)) Slit.correction := by sorry

theorem value_center : leading center = (-1/4:ℂ) := by sorry

theorem scaled_limit : Converges scaled model := by sorry

theorem height_limit (v : ℂ) :
    Tendsto (fun p : ℝ × ℂ =>
      (p.1:ℂ) * (tilt p.1 (focus p.1 p.2) - leading center))
        ((atTop : Filter ℝ) ×ˢ 𝓝 v) (𝓝 (Slit.correction center)) := by sorry

end
end MayerRatios.Focal
