module

public import SphereContributions.KernelDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Normalized chain lengths and the finite correction series. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

/-- Upper Gaussian envelope and a one-step relative error for the return densities. -/
def walkEstimate (p : ℕ → ℝ) (c K : ℝ) : Prop :=
  ∀ s : ℕ, 3 ≤ s → 0 ≤ c - (s:ℝ) * Real.sqrt s * p s ∧
    s * (c - (s:ℝ) * Real.sqrt s * p s) ≤ K

/-- Truncation of the first-correction constant at length m+2. -/
def walkCorrection (p : ℕ → ℝ) (c : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ range m, ((i:ℝ)+2) * p (i+3)) - 2*c*Real.sqrt ((m:ℝ)+2)

/-- The three-chain simplex in the projective coordinates where the third length is one. -/
def thetaIntegral : ℝ :=
  ∫ v : ℝ in Set.Ioi 0, ∫ u : ℝ in Set.Ioi 0, (u*v+u+v)^(-(3/2:ℝ))

end

end SphereContributions
