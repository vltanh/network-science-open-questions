module

public import MayerRatios.ScreenGrowth
public import MayerRatios.Spatial

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- A dimension-dependent differential bound throughout the positive radial interval. -/
theorem dimensionODE {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 ≤ x → x < (growth f)⁻¹ →
      ∃ a : ℝ, HasDerivAt (stepSeries (rooted f)) a x ∧
        c * (stepSeries (rooted f) x)^(d+2) ≤ a := by
  exact Away.power_growth hd hf

/-- Radial bound and critical tail at fixed dimension and interaction. -/
theorem dimensionEdge {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let r := (growth f)⁻¹
    let u := rooted f
    ∃ B : ℝ, 0 < B ∧
      (∀ x : ℝ, 0 ≤ x → x < r → (r-x) * (stepSeries u x)^(d+1) ≤ B) ∧
      ∀ N : ℕ, 1 ≤ N →
        (edgePressure u r - ∑ n ∈ Finset.range N, u n * r^(n+1) / (n+1:ℝ))^(d+1) *
          (N:ℝ)^d ≤ B := by
  exact Away.dimension_tail hd hf (dimensionODE hd hf)

/-- Pointwise decay at the dimension-dependent exponent. -/
theorem dimensionDecay {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ,
      (rooted f n / growth f ^ n)^(2*(d+1)) * (n+1:ℝ)^d ≤ B := by
  obtain ⟨B,hB,h,_⟩ := dimensionEdge hd hf
  exact Away.dimension_decay hd hf ⟨B,hB,h⟩

end
end MayerRatios
