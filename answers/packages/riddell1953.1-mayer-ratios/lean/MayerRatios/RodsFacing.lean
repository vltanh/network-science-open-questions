module

public import MayerRatios.RodsConvexDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Evaluating the two facing triples by the position of their innermost particle. -/
theorem facingValue {τ : Measure ℝ} (ht : Thresholds 1 τ)
    {x h d : ℝ} (hx : 1 ≤ x) (hh : 0 < h) (hw : h < 1)
    (hd : 1 ≤ d) (hl : d < 1+h) (t : ℝ) (z : ℂ) :
    let a := allowed τ d
    let A := 1 + (t:ℂ)*z
    let B := (t:ℂ)^2 * (a:ℂ) * z
    let C := (t:ℂ)*z + (t:ℂ)^2 * (a:ℂ) * z^2
    evaluate τ z (facing x h d a t) =
      A^2 + 2*A*(B+C) + (allowed τ (x+2*h):ℂ)*B^2 +
        2*(allowed τ (x+h):ℂ)*B*C + (allowed τ x:ℂ)*C^2 := by sorry

end
end MayerRatios.Rods
