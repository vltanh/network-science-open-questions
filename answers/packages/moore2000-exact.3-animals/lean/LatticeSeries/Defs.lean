module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset PowerSeries Filter Topology
open scoped PowerSeries
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace LatticeSeries

def series (F : ℝ⟦X⟧) (s : ℝ) := (PowerSeries.exp ℝ).subst (C s * F)

def atom (x : ℝ) := 1 - Real.exp (-x)

def mix (J : Finset ℕ) (w t : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ J, w i * atom (t i * x)

def rate (J : Finset ℕ) (w t : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ J, w i * (t i * Real.exp (-(t i * x)))

def extremal (f : ℝ → ℝ) (g : ℝ) :=
  g ∈ Set.Icc (0:ℝ) 1 ∧ f g = g ∧ ∀ x ∈ Set.Ioc g 1, f x ≤ x

end LatticeSeries
-- END SHARED DEFINITIONS
