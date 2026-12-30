module

public import MayerRatios.FrontDefs
public import MayerRatios.ShoreSplit

@[expose] public section

namespace MayerRatios.Front

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d n m : ℕ} {f a b v : Space d → ℝ} {M s t : ℝ} {A B : Set (Space d)}

open Shore

/-- Complex partition function obtained by scaling a nonnegative field. -/
def grand (f v : Space d → ℝ) (z : ℂ) :=
  ∑' n, (Fields.coeff f v n : ℂ) * z^n

/-- Unsigned connected coefficient for a field. -/
def linked (f v : Space d → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (∫ x, v x * atRoot f v x n) / (n+1:ℝ)

/-- Alternating coefficients of the logarithm. -/
def signed (f v : Space d → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (-1:ℝ)^n * linked f v (n+1)

end
end MayerRatios.Front
