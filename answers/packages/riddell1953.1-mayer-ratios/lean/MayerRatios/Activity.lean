module

public import MayerRatios.Curvature
public import MayerRatios.Quant

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical

/-- Finite enclosures of the exponential growth constant. -/
theorem growthBounds {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    Real.sqrt (9/8) ≤ growth f ∧ growth f ≤ Real.exp 1 ∧
    (∀ n : ℕ, 1 ≤ rooted f n ∧ rooted f n ≤ growth f ^ n) ∧
    (∀ K : ℕ, 0 < K → ∃ j : ℕ, K < 3*j ∧ j ≤ K ∧
      Real.log (growth f) ≤ Real.log (rooted f j) / j + allowance K) ∧
    ∀ n : ℕ, 1 ≤ n → n * Real.log (growth f) - Real.log (rooted f n) ≤
      (1 + Real.log n / Real.log (3/2)) * (6 * Real.log (n+1:ℝ) + 5) := by
  exact Quant.growthBounds initialGrowth treeBounds rootUpper hd hf

/-- Uniform ratio theorem across all dimensions and all repulsive Mayer functions. -/
theorem universalRatio :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      |-(radius f) * (mayer f (n+2) / mayer f (n+1)) - 1| ≤
        K * Real.log (n+2:ℝ) / Real.sqrt (n+1:ℝ) := by
  exact Quant.universalRatio initialGrowth treeBounds curvature rootUpper

/-- The activity radius and the limit of the consecutive coefficient ratio. -/
theorem activityLaw {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    0 < radius f ∧
    Tendsto (fun n => mayer f (n+2) / mayer f (n+1)) atTop (𝓝 (-(radius f)⁻¹)) ∧
    (∀ z : ℂ, ‖z‖ < radius f → Summable (fun n => (mayer f n : ℂ) * z^n)) ∧
    (∀ z : ℂ, radius f < ‖z‖ → ¬Summable (fun n => (mayer f n : ℂ) * z^n)) := by
  exact Quant.activityLaw initialGrowth treeBounds curvature rootUpper hd hf

end MayerRatios
