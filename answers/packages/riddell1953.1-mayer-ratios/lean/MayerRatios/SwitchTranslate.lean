module

public import MayerRatios.SwitchPhase
public import MayerRatios.BarrierThreshold

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b p : ℝ} {s t : ℂ}

/-- Parameters of a nonreal boundary point. -/
theorem atBoundary (hp : 0 < p) (hp' : p ≤ 1) (hs : s ∈ region p)
    (hy : 0 < s.im) (hj : J p s = 0) :
    admissible s.im (T s) ∧ s.re = abscissa s.im (T s) ∧ ratio p = odds s.im (T s) := by sorry

/-- The activity and the translated characteristic function at a boundary point. -/
theorem translated (hp : 0 < p) (hp' : p ≤ 1) (hy : 0 < y) (hπ : y < Real.pi)
    (hb : admissible y b) (he : ratio p = odds y b) :
    let x := abscissa y b
    let z := g p ((x:ℂ) + y*Complex.I)
    z = -((1+2*b*c y)*Real.exp x/(Real.sinc y*p) : ℝ) ∧
      ∀ w, Real.sinc y * H 1 p z (x+w) = W y b w := by sorry

/-- The vertical segment below a crossing maps to the upper half-plane. -/
theorem vertical (hp : 0 < p) (hp' : p ≤ 1) (hy : 0 < y) (hπ : y < Real.pi)
    (hc : 0 < c y) (hb : 0 < b) (he : ratio p = odds y b)
    {v : ℝ} (hv : 0 < v) (hv' : v < y) :
    0 < (g p ((abscissa y b : ℂ) + v*Complex.I)).im := by sorry

end
end MayerRatios.Switch
