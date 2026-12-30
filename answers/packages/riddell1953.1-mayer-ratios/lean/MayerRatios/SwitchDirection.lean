module

public import MayerRatios.SwitchInitial

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b : ℝ} {w : ℂ}

/-- The pair of stationary imaginary roots is simple for all admissible parameters. -/
theorem stationary (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (hw : w.re = 0) (hv : |w.im| = y) :
    (∀ r, W y r w = 0) ∧ deriv (W y b) w ≠ 0 := by sorry

/-- All other imaginary roots are simple and their velocity has positive real part. -/
theorem moving (hy : 0 < y) (hp : y < Real.pi) (hb : admissible y b)
    (hw : w.re = 0) (hv : |w.im| ≠ y) (he : W y b w = 0) :
    enters y b ∧ deriv (W y b) w ≠ 0 ∧ 0 < (-tangent y w / deriv (W y b) w).re := by sorry

/-- Each crossing in the real frequency test gives an imaginary root. -/
theorem arrival (hy : 0 < y) (hp : y < Real.pi) (he : enters y b) :
    ∃ w : ℂ, w.re = 0 ∧ |w.im| ≠ y ∧ W y b w = 0 := by sorry

end
end MayerRatios.Switch
