module

public import MayerRatios.ShoreFieldCompare

@[expose] public section

namespace MayerRatios.Shore

open MeasureTheory Fields
open scoped Classical
noncomputable section

/-- Insertion between ordered activities bounds the change in the logarithm. -/
theorem partCompare {d : ℕ} {f v g : Space d → ℝ} (hf : Repulsive f)
    (hv : Field v) (hg : Field g) (hle : v ≤ g) {z : ℝ} (hz : ∀ x, g x ≤ z) :
    let L := Real.log (part f g) - Real.log (part f v)
    let I := ∫ x, (g x - v x)
    Real.exp (-z * mass f) * I ≤ L ∧ L ≤ I := by
  exact ⟨log_lower hf hv hg hle hz,log_upper hf hv hg hle⟩

end
end MayerRatios.Shore
