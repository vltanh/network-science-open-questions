module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Subadditive
public import Mathlib.Tactic

/-! Normalized tree growth and the independent choices of sites. -/

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

/-- The coefficient of degree n in the product of a monomial with a binomial. -/
def weight (t : ℝ) (k m n : ℕ) : ℝ :=
  if k ≤ n then (m.choose (n - k) : ℝ) * t ^ (n - k) else 0

/-- Component of the mixture at its positive radius.
The pair indexes the size after deletion and the number of free sites. -/
def term (t : ℝ) (a : ℕ × ℕ → ℝ) (n : ℕ) (i : ℕ × ℕ) : ℝ :=
  a i * weight t i.1 i.2 n

/-- Mass at a fixed degree from components with fewer than c n choices. -/
def rare (t c : ℝ) (a : ℕ × ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' i : ℕ × ℕ, if (i.2 : ℝ) < c * n then term t a n i else 0

/-- The normalized derivative coefficient at the negative activity edge. -/
def normalized (R : ℝ) (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (-1) ^ n * ((n : ℝ) + 1) * R ^ n * b (n + 1)

/-- The normalized loss per vertex. -/
def rate (v : ℕ → ℝ) (n : ℕ) : ℝ := -Real.log (v n) / n

/-- Balanced branch sizes in a rooted tree with n edges. -/
def splitSizes (n : ℕ) : Finset ℕ := Finset.Icc ((n + 2) / 3) (2 * n / 3)

/-- The per-edge allowance for descending to the next smaller scale. -/
def allowance (n : ℕ) : ℝ :=
  (6 * Real.log (n + 1 : ℝ) + 5) / n

/-- Upper and lower estimates used on the horizontal and sloping mean offsets. -/
def meanOffset (basal ψ : ℝ) : ℝ := (basal + ψ) / 2

/-- Virial coefficient in the packing-fraction convention at close packing. -/
def scaled (B : ℕ → ℝ) (j : ℕ) : ℝ :=
  B (j + 1) * (Real.pi / (3 * Real.sqrt 2)) ^ j

/-- Logarithmic virial correction at index j = i+1, in packing-fraction units. -/
def correction (B : ℕ → ℝ) (i : ℕ) : ℝ :=
  (scaled B (i + 1) - 3) / ((i : ℝ) + 1)

/-- Term of the pressure integral at density fraction (36/37)³. -/
def probe (B : ℕ → ℝ) (i : ℕ) : ℝ :=
  scaled B (i + 1) * ((36 / 37 : ℝ) ^ 3) ^ (i + 1) / ((i : ℝ) + 1)

/-- Cauchy product of ordinary coefficient sequences. -/
def convolution (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

/-- Coefficients after multiplying an ordinary series by the variable. -/
def forward (f : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else f (n - 1)

/-- Partial sum through index n. -/
def sectionSum (f : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), f i * x ^ i

end

end MayerRatios
