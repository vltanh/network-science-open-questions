module

public import MayerRatios.Compare
public import MayerRatios.TestRates
public import MayerRatios.Break
public import MayerRatios.SharpEdge
public import MayerRatios.RenewInterval

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Coefficient form of U' ≥ U² + x U³/4. -/
theorem universalODE {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) (n : ℕ) :
    let u := rooted f
    convolution u u n + forward (convolution (convolution u u) u) n / 4 ≤
      (n+1:ℝ)*u (n+1) := by
  exact Compare.universalODE gateRenewal gateRates hd hf n

/-- The renewal yields a comparison of every interval with the interval at the origin. -/
theorem renewalIntervals {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (k m : ℕ) :
    let v := fun n => rooted f n / growth f ^ n
    ∑ j ∈ Finset.range m, v (k+j) ≤ ∑ j ∈ Finset.range m, v j := by
  exact Negative.renewalIntervals gateRenewal hd hf k m

/-- Uniform control of the density series at the negative edge. -/
theorem uniformEdge {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (x : ℝ) (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    let r := (growth f)⁻¹
    let U := stepSeries (rooted f)
    Summable (fun n => rooted f n * x^n) ∧
    (∃ a : ℝ, HasDerivAt U a x ∧ (U x)^2 + x*(U x)^3/4 ≤ a) ∧
      (r-x)*(5*r-3*x)*(U x)^2 ≤ 4 := by
  exact Negative.uniformEdge universalODE hd hf x hx hr

/-- Absolute convergence of the pressure at its critical modulus, with a universal bound. -/
theorem edgeSum {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let r := (growth f)⁻¹
    Summable (fun n => rooted f n * r^(n+1) / (n+1:ℝ)) ∧
      edgePressure (rooted f) r ≤ 2 := by
  exact Negative.edgeSum universalODE hd hf

end
end MayerRatios
