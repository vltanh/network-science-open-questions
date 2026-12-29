module

public import LatticeSeries.Stability

public section
open Finset PowerSeries Filter Topology
open scoped PowerSeries
open LatticeSeries
open scoped Classical

namespace LatticeSeriesChallenge

theorem recurrence (F : ℝ⟦X⟧) (s : ℝ) (hf : constantCoeff F = 0) (n : ℕ) :
    ((n:ℝ)+1) * coeff (n+1) (series F s) =
      s * ∑ j ∈ range (n+1), (((j:ℝ)+1) * coeff (j+1) F) * coeff (n-j) (series F s) := by
  exact LatticeSeries.recurrence F s hf n

theorem frontier (J : Finset ℕ) (w size extra bound : ℕ → ℝ) (b : ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i)
    (hb : ∀ i ∈ J, extra i ≤ bound i * b)
    (he : b = ∑ i ∈ J, w i * (size i + extra i))
    (hr : (∑ i ∈ J, w i * bound i) < 1) :
    b ≤ (∑ i ∈ J, w i * size i) / (1 - ∑ i ∈ J, w i * bound i) := by
  exact LatticeSeries.frontier J w size extra bound b hw hb he hr

theorem bracket (f e : ℝ → ℝ) (s l r d : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hl : l ∈ Set.Icc (0:ℝ) 1) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hd : 0 < d) (h : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
      x ≤ y → d * (y-x) ≤ f y - f x) (he : MonotoneOn e (Set.Icc (0:ℝ) 1))
    (hmin : f s ≤ 1) (hmax : 1 ≤ f s + e s)
    (hleft : f l + e l = 1) (hright : f r = 1) :
    l ≤ s ∧ s ≤ r ∧ d * (r-l) ≤ e l := by
  exact LatticeSeries.bracket f e s l r d hs hl hr hd h he hmin hmax hleft hright

theorem scalar (z : ℝ) (hz : 0 ≤ z) :
    (atom z)^2 ≤ 2 * (atom z - z * Real.exp (-z)) := by
  exact LatticeSeries.scalar z hz

theorem dispersion (J : Finset ℕ) (w y : ℕ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (h : ∑ i ∈ J, w i = 1) :
    (∑ i ∈ J, w i * y i)^2 ≤ ∑ i ∈ J, w i * (y i)^2 := by
  exact LatticeSeries.dispersion J w y hw h

theorem curvature (J : Finset ℕ) (w t : ℕ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (ht : ∀ i ∈ J, 0 ≤ t i)
    (h : ∑ i ∈ J, w i = 1) (x : ℝ) (hx : 0 ≤ x) :
    (mix J w t x)^2 ≤ 2 * (mix J w t x - x * rate J w t x) := by
  exact LatticeSeries.curvature J w t hw ht h x hx

theorem diff (J : Finset ℕ) (w t : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (mix J w t) (rate J w t x) x := by
  exact LatticeSeries.diff J w t x

theorem stability (J : Finset ℕ) (w t : ℕ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (ht : ∀ i ∈ J, 0 ≤ t i)
    (h : ∑ i ∈ J, w i = 1) (g u : ℝ) (hg : extremal (mix J w t) g)
    (hgu : g ≤ u) (hu : u ≤ 1) :
    u^2 - g^2 ≤ 4 * (u - mix J w t u) := by
  exact LatticeSeries.stability J w t hw ht h g u hg hgu hu

theorem error (J : Finset ℕ) (w t : ℕ → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (ht : ∀ i ∈ J, 0 ≤ t i)
    (h : ∑ i ∈ J, w i = 1) (g u r b : ℝ) (hg : extremal (mix J w t) g)
    (hgu : g ≤ u) (hu : u ≤ 1)
    (he : u = mix J w t u + r * Real.exp (-(b*u))) :
    (u-g)^2 ≤ 4 * r * Real.exp (-(b*u)) := by
  exact LatticeSeries.error J w t hw ht h g u r b hg hgu hu he

end LatticeSeriesChallenge
