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

open ShiftGap
open scoped Classical

namespace ShiftGapChallenge

theorem line_three (x y z : ℝ) :
    ((x-y)^2 + (y-z)^2 + (z-x)^2) / 2 ≤
      kernel (-x) y z + kernel (-y) x z + kernel (-z) x y := by sorry

theorem random_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Normalized μ) :
    1 ≤ ∫ x, cost μ (-x) ∂μ := by sorry

theorem chord (x y : ℝ) :
    radius x * radius y ≤ |x-y| +
      ((1 + x*y)^2 / (1 + x^2) + (1 + x*y)^2 / (1 + y^2)) / 2 := by sorry

theorem length_spread {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Normalized μ) :
    lengthMean μ ^ 2 ≤ 1 + spread μ := by sorry

theorem at_infinity {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Normalized μ)
    {u : ℝ} (b : Bounds μ u) : spread μ ≤ u := by sorry

theorem cubic {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Normalized μ)
    {u : ℝ} (b : Bounds μ u) : 1 ≤ u^2 * (1 + u) := by sorry

theorem witness_formula (c : ℝ) :
    cost witness c = max (4/5 + Real.sqrt 5 / 25 * |c|) (9 * Real.sqrt 5 / 25 * |c|) := by sorry

theorem sharp_witness :
    IsProbabilityMeasure witness ∧ Normalized witness ∧
      Bounds witness (9 * Real.sqrt 5 / 25) ∧
      ∀ u : ℝ, Bounds witness u → 9 * Real.sqrt 5 / 25 ≤ u := by sorry

theorem interval {r : ℝ} (hr : 0 ≤ r) (hc : r^2 * (1 + r) ≤ 1) :
    4 * r^2 ≤ kappa ∧ kappa ≤ 324/125 := by sorry

theorem area_bound (a b c D : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ D) (sum : a+b+c = 1) (prod : a*b*c = D^2)
    (circ : a*b+b*c+c*a = D^2 + 2*(9 * Real.sqrt 5 / 25)*D) :
    D ≤ 2 * Real.sqrt 5 / 25 ∧
    0 ≤ 1 - (a*b+b*c+c*a) - D^2 - (9 * Real.sqrt 5 / 25)^2 := by sorry

end ShiftGapChallenge
