module

public import DisjointDensity.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensityChallenge

open DisjointDensity

/-- The potential guarantees the required disjoint density. See `lem:penalty`. -/
theorem penalty (s t c e x y f : ℝ)
    (hs : 0 < s) (ht : 0 < t) (hc : 0 < c) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 < f - 51*e/200 * (c*x/s + y/(c*t))) :
    51/100 * (e / Real.sqrt (s*t)) * Real.sqrt (x*y) < f := by sorry

/-- A finite mixture of sufficiently profitable trials has a profitable deterministic realization.
See `lem:trial`. -/
theorem trial (I : Type) [Fintype I] (a gain cost value : I → ℝ)
    (e : ℝ) (he : 1 ≤ e) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hg : 51001/400000 * (e-1/1000000) ≤ ∑ i, a i*gain i)
    (hc : ∑ i, a i*cost i ≤ 1/2)
    (hv : ∀ i, gain i - 51*e/200 * cost i - 1/1000000 ≤ value i) :
    ∃ i, 0 < value i := by sorry

/-- Conditional choice with errors in averaging and in the evaluation of candidates.
See `lem:conditional`. -/
theorem conditional (I : Type) [Fintype I] (a exactValue estimate : I → ℝ)
    (v ε δ : ℝ) (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hv : v - ε ≤ ∑ i, a i * exactValue i)
    (he : ∀ i, |exactValue i - estimate i| ≤ δ)
    (j : I) (hj : ∀ i, estimate i ≤ estimate j) :
    v - ε - 2*δ ≤ exactValue j := by sorry

end DisjointDensityChallenge
