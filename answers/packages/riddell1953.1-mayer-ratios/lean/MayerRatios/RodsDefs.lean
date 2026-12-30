module

public import MayerRatios.ConcavePassCells

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped ComplexConjugate
open Concave

def lag (m : ℕ) (w : ℕ → ℝ) (Z : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ range (m+1), (w i : ℂ) * Z (n-m-i)

/-- A partition function growing by one site with the new activity b n times z. -/
structure Evolution (m : ℕ) (w b : ℕ → ℝ) (z : ℂ) (Z : ℕ → ℂ) : Prop where
  start : Z 0 = 1
  step : ∀ n, Z (n+1) = Z n + (b n : ℂ) * (z * lag m w Z n)

/-- Nonnegative orientation of a pair and the same pair completed by a turn through arg z. -/
def Turn (z x y : ℂ) : Prop :=
  0 ≤ (conj x * y).im ∧ 0 ≤ (conj y * (z*x)).im

def factor (m : ℕ) (w : ℕ → ℝ) (i j : ℕ) :=
  ∑ k ∈ range (m+1), if m+1+k ≤ i-j + (j-i) then w k else 0

/-- Pair products on the prefix of sites strictly below N. -/
def prefixWeight {ι : Type} [Fintype ι] (m : ℕ) (w : ℕ → ℝ) (N : ℕ) (u : ι → ℕ) : ℝ :=
  if ∀ i, u i < N then
    ∏ e ∈ (⊤ : SimpleGraph ι).edgeFinset, factor m w (u e.out.1) (u e.out.2)
  else 0

abbrev Axis := Space 1

def discrete (μ : Measure Axis) (m : ℕ) (w : ℕ → ℝ) (a : Axis → ℕ)
    (N r : ℕ) :=
  (∫ X : Fin r → Axis, prefixWeight m w N (a ∘ X) ∂Measure.pi (fun _ => μ)) / r.factorial

def partition (μ : Measure Axis) (m : ℕ) (w : ℕ → ℝ) (a : Axis → ℕ)
    (z : ℂ) (N : ℕ) : ℂ :=
  ∑' r, (discrete μ m w a N r : ℂ) * z^r

def point (m : ℕ) (x : Axis) := ⌊((m:ℝ)+1)*(x 0+m)⌋₊

def cutoff (m : ℕ) (s : Option ℝ) :=
  match s with
  | none => (m+1)^3
  | some t => point m (fun _ => t) + 1

def before (s : Option ℝ) (x : Axis) : Prop :=
  match s with
  | none => True
  | some t => x 0 ≤ t

def coefficient (μ : Measure Axis) (τ : Measure ℝ) (s : Option ℝ) (r : ℕ) :=
  (∫ X : Fin r → Axis, if ∀ i, before s (X i) then boltzmann (thresholdGas τ) X else 0
      ∂Measure.pi (fun _ => μ)) / r.factorial

def grand (μ : Measure Axis) (τ : Measure ℝ) (s : Option ℝ) (z : ℂ) :=
  ∑' r, (coefficient μ τ s r : ℂ) * z^r

end
end MayerRatios.Rods
