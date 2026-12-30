module

public import MayerRatios.GasDefs

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

open Finset MeasureTheory

/-- A hard core together with a separated forbidden interval of distances. -/
def shell (b : ℝ) (x : Space 1) : ℝ :=
  if |x 0| < 3 ∨ b ≤ |x 0| ∧ |x 0| < 6 then 1 else 0

/-- Signed rooted coefficients without a change of length scale. -/
def moment {d : ℕ} (f : Space d → ℝ) (n : ℕ) :=
  (-1:ℝ)^n * (n+1:ℝ) * graphMayer f (n+1)

/-- The matrix on monomials of degree less than n, evaluated on a square. -/
def hankel (u : ℕ → ℝ) (n : ℕ) (c : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, c i * c j * u (i.val + j.val)

/-- The complement of the radial distribution function at a pair displacement. -/
def thresholdGas (τ : Measure ℝ) (x : Space 1) := 1 - τ.real (Set.Iic |x 0|)

/-- A positive core radius a, with threshold distances at most twice the core. -/
structure Thresholds (a : ℝ) (τ : Measure ℝ) : Prop where
  pos : 0 < a
  law : IsProbabilityMeasure τ
  bounds : ∀ᵐ t ∂τ, t ∈ Set.Icc a (2*a)
  support : ∀ b : ℝ, a < b → 0 < τ (Set.Iio b)

/-- Column zero of the n-th power of a tridiagonal matrix. -/
def firstColumn (J : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | n+1, j => ∑ k ∈ Finset.range (j+2), J j k * firstColumn J n k

/-- The operator bound is tested on finite principal blocks. -/
structure JacobiModel (M : ℕ → ℝ) (B : ℝ) (J : ℕ → ℕ → ℝ) : Prop where
  symm : ∀ i j, J i j = J j i
  band : ∀ i j, i+1 < j → J i j = 0
  bound : ∀ n (c : Fin n → ℝ),
    ∑ i : Fin n, (∑ j : Fin n, J i j * c j)^2 ≤ B^2 * ∑ i : Fin n, c i ^ 2
  powers : ∀ n, firstColumn J n 0 = M n

end
end MayerRatios
