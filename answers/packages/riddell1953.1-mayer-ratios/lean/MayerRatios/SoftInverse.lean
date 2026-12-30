module

public import MayerRatios.SoftDefs

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

/-- Iteration from zero gives the local inverse uniformly on compact sets
where the hard shell numerator does not vanish. -/
theorem invert (b : ℝ) {K : Set ℂ} (hK : IsCompact K) (hn : ∀ s ∈ K, factor b s ≠ 0)
    {R ε : ℝ} (hR : 1 ≤ R) (he : 0 < ε) :
    ∃ M : ℝ, R < M ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ f, Control b M δ f →
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A K ∧
      (∀ s ∈ K, s = A s * kernel f s (A s)) ∧
      (∀ s ∈ K, ∀ z : ℂ, ‖z‖ ≤ R → s = z * kernel f s z → A s = z) ∧
      (∀ x : ℝ, (x:ℂ) ∈ K → (A x).im = 0) ∧
      (∀ s ∈ K, ‖A s - change b s‖ < ε ∧ ‖deriv A s - deriv (change b) s‖ < ε) := by sorry

end
end MayerRatios.Soft
