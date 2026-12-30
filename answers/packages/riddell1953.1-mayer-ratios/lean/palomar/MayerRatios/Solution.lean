module

public import MayerRatios.Consecutive
public import MayerRatios.Positive
public import MayerRatios.Rods

@[expose] public section

open MayerRatios

namespace MayerRatiosChallenge

open Filter Topology Finset MeasureTheory
open scoped BigOperators Classical

variable {d : ℕ}

/-- The signed connected graph definition equals the rooted tree definition at every order. -/
theorem graphMayer_eq_mayer {f : Space d → ℝ} (hf : Repulsive f) :
    graphMayer f = mayer f := by
  exact MayerRatios.graphMayer_eq_mayer hf

/-- Positive activity, with no assumption of analyticity at high activity. -/
theorem thermodynamic {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    (∀ t, Tendsto (fun N => boxPressure f N t) atTop (𝓝 (physicalPressure f t))) ∧
    (∀ t, 0 ≤ physicalPressure f t ∧ physicalPressure f t ≤ Real.exp t) ∧
    ConvexOn ℝ Set.univ (physicalPressure f) := by
  exact MayerRatios.thermodynamic hd hf

/-- The positive-activity pressure coincides with the signed Mayer series through its radius. -/
theorem pressureSeries {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (t : ℝ) (ht : Real.exp t ≤ radius f) :
    HasSum (fun n => graphMayer f n * Real.exp t ^ n) (physicalPressure f t) := by
  exact MayerRatios.pressureSeries hd hf t ht

/-- Version of the uniform ratio theorem for the signed connected graph integral. -/
theorem graphRatio : ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      |-(radius f) * (graphMayer f (n+2) / graphMayer f (n+1)) - 1| ≤
        K * Real.log (n+2:ℝ) / Real.sqrt (n+1:ℝ) := by
  exact MayerRatios.graphRatio

/-- The activity radius and the limit of the consecutive coefficient ratio. -/
theorem activityLaw {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    0 < radius f ∧
    Tendsto (fun n => mayer f (n+2) / mayer f (n+1)) atTop (𝓝 (-(radius f)⁻¹)) ∧
    (∀ z : ℂ, ‖z‖ < radius f → Summable (fun n => (mayer f n : ℂ) * z^n)) ∧
    (∀ z : ℂ, radius f < ‖z‖ → ¬Summable (fun n => (mayer f n : ℂ) * z^n)) := by
  exact MayerRatios.activityLaw hd hf

/-- Holomorphic continuation of the pressure on the angular domain in physical units. -/
theorem pressureContinuation {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    ∃ P : ℂ → ℂ,
      (∀ z : ℂ, ‖z‖ < radius f → HasSum (fun n => (mayer f n : ℂ) * z^n) (P z)) ∧
      ∀ z : ℂ, ‖z‖ < radius f * (1 + (1+z.re/‖z‖)/2^35) → DifferentiableAt ℂ P z := by
  exact MayerRatios.pressureContinuation hd hf

/-- No analytic germ at the negative endpoint can continue the pressure from the disc. -/
theorem pressureSingularity {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    ¬∃ P : ℂ → ℂ, AnalyticAt ℂ P (-(radius f : ℂ)) ∧
      ∀ᶠ z in 𝓝[Metric.ball (0:ℂ) (radius f)] (-(radius f : ℂ)),
        P z = ∑' n, (mayer f n : ℂ) * z^n := by
  exact MayerRatios.pressureSingularity hd hf

/-- Signs, consecutive ratios and the circle of convergence for the graph integrals. -/
theorem consecutiveCoefficients {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    0 < radius f ∧ (∀ n : ℕ, 0 < (-1:ℝ)^n * graphMayer f (n+1)) ∧
    Tendsto (fun n => graphMayer f (n+2) / graphMayer f (n+1)) atTop (𝓝 (-(radius f)⁻¹)) ∧
    (∀ z : ℂ, ‖z‖ < radius f → Summable (fun n => (graphMayer f n : ℂ) * z^n)) ∧
    (∀ z : ℂ, radius f < ‖z‖ → ¬Summable (fun n => (graphMayer f n : ℂ) * z^n)) := by
  exact MayerRatios.consecutiveCoefficients hd hf

/-- The exceptional point is exactly the negative endpoint of the activity disc. -/
theorem uniqueSingularity {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (w : ℂ) (hw : ‖w‖ = radius f) :
    (¬∃ P : ℂ → ℂ, AnalyticAt ℂ P w ∧
      ∀ᶠ z in 𝓝[Metric.ball (0:ℂ) (radius f)] w,
        P z = ∑' n, (graphMayer f n : ℂ) * z^n) ↔ w = -(radius f : ℂ) := by
  exact MayerRatios.uniqueSingularity hd hf w hw

end MayerRatiosChallenge
