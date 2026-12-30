module

public import MayerRatios.Shift

@[expose] public section

namespace MayerRatios.Difference

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Numerator in the first-difference recurrence before the shift by one. -/
def drift (t : ℝ) (k m n : ℕ) := t * m - (1+t)*((n:ℝ)-k)

def central (t h : ℝ) (n : ℕ) (b : ℕ × ℕ) : Prop :=
  1/16384 * (n:ℝ) ≤ b.2 ∧ |drift t b.1 b.2 n| ≤ 8*(1+t)*h*n

def scale (n : ℕ) := 64 * (Real.log (n+1:ℝ) / Real.sqrt (n+1:ℝ))

end
end MayerRatios.Difference
