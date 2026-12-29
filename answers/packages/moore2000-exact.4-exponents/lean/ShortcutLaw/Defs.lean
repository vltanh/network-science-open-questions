module
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination

@[expose] public section
open Finset PowerSeries Filter Topology
open scoped PowerSeries
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ShortcutLaw

def kernel (F : ℝ⟦X⟧) (c s : ℝ) : ℝ⟦X⟧ :=
  C c * (PowerSeries.exp ℝ).subst (C s * F)

def mass (F T : ℝ⟦X⟧) (n : ℕ) : ℝ := coeff (n+1) (F.subst T)

def N (n : ℕ) := (n:ℝ) + 1

def phase (u w : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  if |x| ≤ Real.pi then Real.exp (N n * u n x) * Real.cos (N n * w n x) else 0

structure Estimates (u w : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (B a : ℝ) : Prop where
  pos : 0 < a
  cont : ∀ n, Continuous (u n) ∧ Continuous (w n)
  quad : ∀ n x, |u n x - (-(v n/2) * x^2)| ≤ B * |x|^3
  cubic : ∀ n x, |w n x| ≤ B * |x|^3
  peak : ∀ n x, |x| ≤ Real.pi → u n x ≤ -a * x^2

end ShortcutLaw
-- END SHARED DEFINITIONS
