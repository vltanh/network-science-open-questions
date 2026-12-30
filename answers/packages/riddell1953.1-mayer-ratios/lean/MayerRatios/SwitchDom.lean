module

public import MayerRatios.SwitchTranslate
public import MayerRatios.SwitchReal
public import MayerRatios.SwitchCompact

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b p : ℝ} {s t : ℂ}

/-- Every nontrivial pair can be perturbed to increase its horizontal separation. -/
theorem separate (hp : 0 < p) (hp' : p ≤ 1) (he : pair p s t) (hn : s ≠ t)
    {U : Set ℂ} (ho : IsOpen U) (hu : s ∈ U) :
    ∃ s' ∈ U, ∃ t', pair p s' t' ∧ t.re-s.re < t'.re-s'.re := by sorry

/-- On and below the threshold the continued root cannot lose dominance. -/
theorem dominates (hp : 0 < p) (hp' : p ≤ 1) (hk : ratio p ≤ threshold)
    (hs : 0 < s.im) (hy : s.im < Real.pi) (ht : 0 < (s * Complex.exp s).im)
    (hz : 0 < (g p s).im) (he : pair p s t) (hn : t ≠ s) : t.re < s.re := by sorry

end
end MayerRatios.Switch
