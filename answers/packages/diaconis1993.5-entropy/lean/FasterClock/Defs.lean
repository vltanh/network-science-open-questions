module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace FasterClock

def av {ι : Type} [Fintype ι] (w g : ι → ℝ) := ∑ i, w i * g i

def mass {ι : Type} [Fintype ι] (w g : ι → ℝ) := ∑ i, w i * g i ^ 2

def profile (l c t : ℝ) := (1+l^2)/2 * c * Real.exp (-2*l*t)

def loss (l c t : ℝ) := (l + l^3) * c * Real.exp (-2*l*t)

def budget (h k : ℝ → ℝ) (a b : ℝ) :=
  h b ^ 2 + ∫ t in a..b, (h t ^ 2 + k t ^ 2)

def controlled {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → ℝ)
    (l c : κ → ℝ) (h k : ι → ℝ → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∀ j, 1 ≤ l j) ∧ (∀ j, 0 ≤ c j) ∧
  (∀ i, Continuous (k i)) ∧ (∀ i t, HasDerivAt (h i) (k i t) t) ∧
  (∀ t, (∑ i, w i * (h i t)^2) ≤ ∑ j, l j * c j * Real.exp (-2*l j*t)) ∧
  (∀ t, (∑ i, w i * (k i t)^2) ≤ ∑ j, (l j)^3 * c j * Real.exp (-2*l j*t))

end FasterClock
-- END SHARED DEFINITIONS
