module

public import MayerRatios.SwitchOdds

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b p : ℝ} {s t : ℂ}

/-- Phase tests for the inverse activity. -/
theorem phaseJ (hp : 0 < p) (hp' : p ≤ 1) (hs : 0 ≤ s.im) (hy : s.im < Real.pi) :
    B 1 p s ≠ 0 ∧
    (s * Complex.exp s).im = Real.exp s.re * s.im * T s ∧
    (g p s).im = Real.exp s.re * s.im * J p s /
      (p * ‖1 + (q p s.re:ℂ)*Complex.exp (-(s.im:ℂ)*Complex.I)‖^2) := by sorry

/-- The closed region stays inside the strip and to the right of the vertical line at −1. -/
theorem strip (hp : 0 < p) (hp' : p ≤ 1) (hs : s ∈ region p) :
    s.im < Real.pi ∧ -1 ≤ s.re ∧ B 1 p s ≠ 0 := by sorry

/-- Positive imaginary activity on the pressure branch lies in the open region. -/
theorem pressureInside (hp : 0 < p) (hp' : p ≤ 1)
    (hs : 0 < s.im) (hy : s.im < Real.pi) (ht : 0 < (s * Complex.exp s).im)
    (hz : 0 < (g p s).im) : 0 < T s ∧ 0 < J p s := by sorry

end
end MayerRatios.Switch
