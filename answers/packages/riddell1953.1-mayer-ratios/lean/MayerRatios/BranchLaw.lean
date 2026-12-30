module

public import MayerRatios.Branch
public import MayerRatios.Suscept

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- A lower bound on the cumulative susceptibility at the critical radius. -/
theorem markedMass {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (N : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    let r := (growth f)⁻¹
    let α := 2 * (rooted f 2 - 1)
    H - (2*r*H^2 + α*r^2*H^3)/(N+1:ℝ) ≤
      ∑ j ∈ Finset.range (N+1), (j+1:ℝ) * rooted f j * r^j := by
  exact Suscept.markedMass hd hf (pairBranch hd hf) N H hH

/-- Divergence and the lower radial exponent of the susceptibility. -/
theorem markedEdge {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let r := (growth f)⁻¹
    let α := 2 * (rooted f 2 - 1)
    let χ := stepSeries (fun j : ℕ => (j+1:ℝ) * rooted f j)
    Tendsto χ (𝓝[<] r) atTop ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ x in 𝓝[<] r, 1 ≤ (r-x)*χ x^2*(2*α*r+δ) := by
  exact Suscept.markedEdge hd hf (pairBranch hd hf)

end
end MayerRatios
