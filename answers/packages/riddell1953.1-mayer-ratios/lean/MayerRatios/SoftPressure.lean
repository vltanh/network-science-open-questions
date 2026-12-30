module

public import MayerRatios.SoftVolume
public import MayerRatios.SoftBounds
public import MayerRatios.Enclosure

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

/-- Equation `eq:softpole`, coefficient form. -/
theorem renew (hf : Law f) (hp : State f p) (hr : 0 < r) (n : ℕ) :
    (walk f r (n+1) p : ℂ) = (r:ℂ)⁻¹ * walk f r n (gap f) -
      ∑ j ∈ range (n+1), corr f r j p * walk f r (n-j) (gap f) := by sorry

/-- The pressure equation `eq:softidentity` throughout the controlled real interval. -/
theorem identity (hf : Law f) {ε : ℝ} (hc : Control b M ε f) {z : ℝ} (hz : 0 < z)
    (hm : z < M) :
    let P := physicalPressure f (Real.log z)
    0 < P ∧ (P:ℂ) = z * kernel f P z := by sorry

end
end MayerRatios.Soft
