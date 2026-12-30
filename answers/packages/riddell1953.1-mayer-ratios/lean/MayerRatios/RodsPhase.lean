module

public import MayerRatios.RodsOrientation
public import MayerRatios.RodsConvexDefs
public import MayerRatios.RodsPhaseArea

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

namespace Phase

/-- The sector condition up to the last site of a prefix. -/
structure Prefix (m n : ℕ) (z : ℂ) (Z : ℕ → ℂ) : Prop where
  ne : ∀ i ≤ n, Z i ≠ 0
  turn : ∀ i j, i ≤ j → j ≤ n → j ≤ i+m+1 → Turn z (Z i) (Z j)

/-- The delayed average determines a sector containing the last window of the prefix. -/
structure Frame (m n : ℕ) (w : ℕ → ℝ) (z : ℂ) (Z : ℕ → ℂ) : Prop extends Prefix m n z Z where
  live : lag m w Z n ≠ 0
  delayed : ∀ i, n-m ≤ i → i ≤ n → Turn z (lag m w Z n) (Z i)

end Phase

/-- The phase of the partition function advances by at most arg z over one core length. -/
theorem positivePhase {m : ℕ} {w b : ℕ → ℝ} {z : ℂ} {Z : ℕ → ℂ}
    (hw : ∀ i, 0 ≤ w i) (hc : LogGrid w)
    (ht : ∑ i ∈ range (m+1), w i = 1)
    (hb : ∀ i, 0 ≤ b i) (hz : 0 < z.im) (he : Evolution m w b z Z) :
    (∀ n, Z n ≠ 0) ∧ (∀ i j, i ≤ j → j ≤ i+m+1 → Turn z (Z i) (Z j)) := by sorry

end
end MayerRatios.Rods
