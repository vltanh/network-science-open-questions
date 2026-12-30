module

public import MayerRatios.SoftPath
public import MayerRatios.SmoothFailure

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Soft

/-- Theorem `th:robust`. No holomorphic upper continuation of the pressure germ
exists and every shifted Hankel test eventually fails near each narrow gap. -/
theorem softObstruction :
    ∀ᶠ b : ℝ in 𝓝[>] 3, ∃ δ : ℝ, 0 < δ ∧ ∀ f : Space 1 → ℝ, Repulsive f →
      (∀ x : Space 1, 6 ≤ |x 0| → f x = 0) →
      (∫ t : ℝ in Set.Icc 0 6, |f (fun _ => t) - shell b (fun _ => t)|) < δ →
      (¬ ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {z | 0 < z.im ∨ ‖z‖ < r} ∧
        ∀ᶠ x : ℝ in 𝓝[>] 0, F x = (physicalPressure f (Real.log x) : ℂ)) ∧
      ∀ j : ℕ, ∃ k : ℕ, ∃ c : Fin k → ℝ, hankel (fun n => moment f (n+j)) k c < 0 := by sorry

/-- A smooth potential can pass a prescribed finite family of tests
while having a negative square for every shift. -/
theorem smoothTails (J m : ℕ) :
    ∃ V : Space 1 → ℝ, (∀ n : ℕ, ContDiff ℝ n V) ∧ HasCompactSupport V ∧
      (∀ x, 0 ≤ V x) ∧ (∀ x, V (-x) = V x) ∧
      let f := fun x => 1 - Real.exp (-V x)
      Repulsive f ∧
      (∀ j ≤ J, ∀ c : Fin m → ℝ, c ≠ 0 → 0 < hankel (fun n => moment f (n+j)) m c) ∧
      ∀ j : ℕ, ∃ k : ℕ, ∃ c : Fin k → ℝ, hankel (fun n => moment f (n+j)) k c < 0 := by sorry

end
end MayerRatios
