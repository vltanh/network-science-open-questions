module

public import MayerRatios.SwitchNear
public import MayerRatios.SwitchLoss
public import MayerRatios.LowBarrier

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier Threshold

variable {y b p : ℝ} {s t : ℂ}

/-- At full width there is a sharp transition in the limiting location of partition zeros. -/
theorem barrierTransition :
    let K := sInf {r : ℝ | ∃ y b : ℝ, 0 < y ∧ y < Real.pi ∧
      (0 < -Real.cos y ∧ 0 < b ∧ ∃ v : ℝ, Real.pi < v ∧ 1+2*b*Real.cos v = 0 ∧
        Real.sinc y*v = 2*b*(-Real.cos y)*Real.sin v) ∧
      r = b*Real.exp ((-Real.cos y+b)/Real.sinc y)/(1+2*b*(-Real.cos y))}
    0 < K ∧ ∀ p : ℝ, 0 < p → p ≤ 1 →
      ((1-p)/p ≤ K → ∀ A : Set ℂ, IsCompact A →
        (∀ z ∈ A, z.im ≠ 0 ∨ -radius (barrier 1 p) < z.re) →
        ∀ᶠ L : ℝ in atTop, ∀ z ∈ A, gasSum (barrier 1 p) (Set.Icc 0 (fun _ => L)) z ≠ 0) ∧
      (K < (1-p)/p → ∃ A : Set ℂ, IsCompact A ∧ (∀ z ∈ A, 0 < z.im) ∧
        ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℝ in atTop,
          zerosAtLeast (gasSum (barrier 1 p) (Set.Icc 0 (fun _ => L))) A (η*L)) := by sorry

end
end MayerRatios
