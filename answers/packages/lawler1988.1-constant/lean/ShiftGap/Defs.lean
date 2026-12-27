module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open MeasureTheory
open scoped Classical ENNReal
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ShiftGap

/-- The laws are centered with variance one. -/
structure Normalized (μ : Measure ℝ) : Prop where
  first : Integrable (fun x : ℝ => x) μ
  second : Integrable (fun x : ℝ => x ^ 2) μ
  mean : (∫ x : ℝ, x ∂μ) = 0
  moment : (∫ x : ℝ, x ^ 2 ∂μ) = 1

def radius (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)

def kernel (c x y : ℝ) : ℝ := |(x + c)^2 - (y + c)^2| / 2

def cost (μ : Measure ℝ) (c : ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, kernel c z.1 z.2 ∂μ.prod μ

def spread (μ : Measure ℝ) : ℝ :=
  ∫ z : ℝ × ℝ, |z.1 - z.2| ∂μ.prod μ

def lengthMean (μ : Measure ℝ) : ℝ := ∫ x, radius x ∂μ

def Bounds (μ : Measure ℝ) (u : ℝ) : Prop :=
  0 ≤ u ∧ ∀ c : ℝ, cost μ c ≤ u * radius c

/-- Infimum over simultaneous bounds on all shifts, in the squared normalization. -/
def kappa : ℝ :=
  sInf {v : ℝ | ∃ (μ : Measure ℝ) (u : ℝ),
    IsProbabilityMeasure μ ∧ Normalized μ ∧ Bounds μ u ∧ v = 4 * u ^ 2}

def witness : Measure ℝ :=
  ENNReal.ofReal (1 / 10) • Measure.dirac (-Real.sqrt 5) +
  ENNReal.ofReal (4 / 5) • Measure.dirac 0 +
  ENNReal.ofReal (1 / 10) • Measure.dirac (Real.sqrt 5)

end ShiftGap
-- END SHARED DEFINITIONS
