module

public import MayerRatios.SectorWeak
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

namespace MayerRatios.Sector.Smooth

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped ContDiff

/-- Each coordinate records a derivative, with the uniform norm.
On functions supported on [1,2] the product topology gives smooth convergence. -/
abbrev Jets := ℕ → BoundedContinuousFunction ℝ ℝ

structure Density (u : Jets) : Prop where
  nonneg : ∀ x, 0 ≤ u 0 x
  support : ∀ n x, x ∉ Set.Icc (1:ℝ) 2 → u n x = 0
  mass : (∫ x, u 0 x) = 1
  slope : ∀ n x, HasDerivAt (u n) (u (n+1) x) x

abbrev Family := {u : Jets // Density u}

def Positive (u : Jets) : Prop := ∀ x ∈ Set.Ioo (1:ℝ) 2, 0 < u 0 x

def measure (u : Jets) : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (u 0 x))

def average (u : Jets) (s : ℂ) := ∫ t, (u 0 t : ℂ) * Complex.exp ((t:ℂ)* -s)

def Located (u : Jets) (l r : ℝ) : Prop := ∀ t, t ∉ Set.Icc l r → u 0 t = 0

/-- Push a density on [1,2] into the interval beginning at c of length 1/d. -/
def rescale (u : Jets) (c d : ℝ) : Jets := fun n =>
  d^(n+1) • (u n).compContinuous ⟨fun x => 1+d*(x-c), by fun_prop⟩

/-- Superpose a background density and a pair of narrow bumps. -/
def addPair (u v : Jets) (h X : ℝ) : Jets :=
  (Peaks.total h X)⁻¹ • (u + Peaks.tiny h X • rescale v (1+h) (X^2) +
    Peaks.tiny (3*h) X • rescale v 1 (X^2))

end
end MayerRatios.Sector.Smooth
