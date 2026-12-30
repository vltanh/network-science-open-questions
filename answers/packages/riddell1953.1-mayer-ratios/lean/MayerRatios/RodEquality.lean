module

public import MayerRatios.Tonks
public import MayerRatios.Abel
public import MayerRatios.Rigidity
public import MayerRatios.Equal

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- The equation of state for rods at negative activity, including its endpoint. -/
theorem rodPressure {a : ℝ} (ha : 0 < a) :
    let u := rooted (fun x : Space 1 => if |x 0| < a then (1:ℝ) else 0)
    let q := edgePressure u
    (∀ x : ℝ, 0 ≤ x → x < 2 / Real.exp 1 →
      q x = x * Real.exp (q x / 2) ∧ x * stepSeries u x * (1-q x/2) = q x) ∧
    q (2 / Real.exp 1) = 2 := by
  exact Tonks.rodPressure rodRecursion ha

/-- Equivalent equality cases in the coefficient, growth and critical pressure bounds. -/
theorem rodEquality {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    let eq := d = 1 ∧ ∀ i : Fin d, ∀ᵐ x ∂volume,
      f x = if |x i| < mass f / 2 then (1:ℝ) else 0
    (rooted f 2 = 9/8 ↔ eq) ∧
    (growth f = Real.exp 1 / 2 ↔ eq) ∧
    (edgePressure (rooted f) (growth f)⁻¹ = 2 ↔ eq) := by
  exact Equal.rodEquality triangleRigidity rodPressure hd hf

end
end MayerRatios
