module

public import MayerRatios.BarrierOverInverse
public import MayerRatios.ThresholdDefs
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

/-- Thresholds on the unit-to-double interval, with the weak topology. -/
abbrev Laws := ProbabilityMeasure (Set.Icc (1:ℝ) 2)

def law (μ : Laws) := Measure.map (fun x => x.val) (μ : Measure (Set.Icc (1:ℝ) 2))

def kernel (τ : Measure ℝ) (s : ℂ) := Threshold.F τ (-s)

def tilt (τ : Measure ℝ) (X : ℝ) (w : ℂ) := kernel τ (X+w) / kernel τ X

def axis (v : ℝ) := Complex.I * (v:ℂ)

/-- Local absence of roots to the right, tested on a closed half disk. -/
def Test (τ : Measure ℝ) (ε M : ℝ) : Prop :=
  ∃ X v r : ℝ, 2*M < X ∧ 0 < r ∧ r < 1/2 ∧ r < ε*(1-r) ∧
    tilt τ X (axis v) ≠ 0 ∧
    let ξ := (1 + axis v / X) / tilt τ X (axis v)
    ‖ξ - 1‖ < r ∧ ∀ w : ℂ, 0 ≤ w.re → ‖w‖ ≤ 2*r →
      1 + w / X ≠ ξ * tilt τ X w

/-- Balanced two-length limit for exponentially tilted transforms. -/
def Balanced (h : ℝ) (τ : ℝ → Measure ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop,
    ∀ w : ℂ, 0 ≤ w.re → ‖w‖ ≤ C*X →
      ‖tilt (τ X) X w - Barrier.Over.D h w / 2‖ < δ

/-- A uniform bound on the scaled variance under the tilted law. -/
def Concentrated (τ : Measure ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → ∃ b : ℝ,
    (1+x^2) * (∫ t, (t-b)^2 * Real.exp (-x*t) ∂τ) ≤ C * ∫ t, Real.exp (-x*t) ∂τ

end
end MayerRatios.Sector
