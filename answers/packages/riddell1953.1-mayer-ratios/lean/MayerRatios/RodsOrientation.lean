module

public import MayerRatios.RodsDefs

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped ComplexConjugate

/-- The adjacent translates of log-concave weights preserve orientation on a window. -/
theorem orientation {m n : ℕ} {w : ℕ → ℝ} {Z : ℕ → ℂ} (hw : Concave.Weights (m+1) w)
    (ho : ∀ i j : ℕ, i ≤ j → j ≤ m+1 →
      0 ≤ (conj (Z (n+1-m-j)) * Z (n+1-m-i)).im) :
    0 ≤ (conj (lag m w Z n) * lag m w Z (n+1)).im := by sorry

end
end MayerRatios.Rods
