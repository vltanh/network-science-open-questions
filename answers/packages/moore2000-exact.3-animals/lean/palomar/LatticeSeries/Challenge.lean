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

open scoped PowerSeries
open LatticeSeries
open scoped Classical

namespace LatticeSeriesChallenge

theorem recurrence (F : ℝ⟦X⟧) (s : ℝ) (hf : constantCoeff F = 0) (n : ℕ) :
    ((n:ℝ)+1) * coeff (n+1) (series F s) =
      s * ∑ j ∈ range (n+1), (((j:ℝ)+1) * coeff (j+1) F) * coeff (n-j) (series F s) := by sorry

theorem frontier (J : Finset ℕ) (w size extra bound : ℕ → ℝ) (b : ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i)
    (hb : ∀ i ∈ J, extra i ≤ bound i * b)
    (he : b = ∑ i ∈ J, w i * (size i + extra i))
    (hr : (∑ i ∈ J, w i * bound i) < 1) :
    b ≤ (∑ i ∈ J, w i * size i) / (1 - ∑ i ∈ J, w i * bound i) := by sorry

theorem bracket (f e : ℝ → ℝ) (s l r d : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hl : l ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 < d) (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      x ≤ y → d * (y-x) ≤ f y - f x) (he : MonotoneOn e (Set.Icc (0:ℝ) 1))
    (hmin : f s ≤ 1) (hmax : 1 ≤ f s + e s)
    (hleft : f l + e l = 1) (hright : f r = 1) :
    l ≤ s ∧ s ≤ r ∧ d * (r-l) ≤ e l := by sorry

theorem scalar (z : ℝ) (hz : 0 ≤ z) :
    (atom z)^2 ≤ 2 * (atom z - z * Real.exp (-z)) := by sorry

theorem dispersion (J : Finset ℕ) (w y : ℕ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (h : ∑ i ∈ J, w i = 1) :
    (∑ i ∈ J, w i * y i)^2 ≤ ∑ i ∈ J, w i * (y i)^2 := by sorry

theorem curvature (J : Finset ℕ) (w t : ℕ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (ht : ∀ i ∈ J, 0 ≤ t i)
    (h : ∑ i ∈ J, w i = 1) (x : ℝ) (hx : 0 ≤ x) :
    (mix J w t x)^2 ≤ 2 * (mix J w t x - x * rate J w t x) := by sorry

theorem diff (J : Finset ℕ) (w t : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (mix J w t) (rate J w t x) x := by sorry

theorem stability (J : Finset ℕ) (w t : ℕ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (ht : ∀ i ∈ J, 0 ≤ t i)
    (h : ∑ i ∈ J, w i = 1) (g u : ℝ) (hg : extremal (mix J w t) g)
    (hgu : g ≤ u) (hu : u ≤ 1) :
    u^2 - g^2 ≤ 4 * (u - mix J w t u) := by sorry

theorem error (J : Finset ℕ) (w t : ℕ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (ht : ∀ i ∈ J, 0 ≤ t i)
    (h : ∑ i ∈ J, w i = 1) (g u r b : ℝ) (hg : extremal (mix J w t) g)
    (hgu : g ≤ u) (hu : u ≤ 1)
    (he : u = mix J w t u + r * Real.exp (-(b*u))) :
    (u-g)^2 ≤ 4 * r * Real.exp (-(b*u)) := by sorry

end LatticeSeriesChallenge
