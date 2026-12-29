module

public import DisjointDensity.LiftDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DisjointDensityChallenge

open DisjointDensity

/-- The incidence graph of a shifted affine plane has small discrepancy. See `lem:incidence`. -/
theorem incidence (K : Type) [Field K] [Fintype K] (c : K) :
    (∀ p, ∑ q, adjacency (plane c) p q = Fintype.card K) ∧
    Near (adjacency (plane c)) (times (Fintype.card K) (uniform (Fiber K)))
      (Real.sqrt (Fintype.card K)) := by sorry

/-- Replacing parallel edges by disjoint incidence graphs preserves exact regularity.
See `lem:simplicity`. -/
theorem simplicity (V K : Type) [Fintype V] [Field K] [Fintype K]
    (L : V → V → Finset K) (D : ℕ) (h : regularLabels L D) :
    Simple (simpleLift L) ∧ Regular (simpleLift L) (D * Fintype.card K) := by sorry

/-- Uniform error for a simultaneous lift of all edge occurrences.
See `thm:fiberError`. -/
theorem fiberError (V K : Type) [Fintype V] [Field K] [Fintype K]
    (L : V → V → Finset K) (D : ℕ) (h : regularLabels L D) :
    Near (adjacency (simpleLift L))
      (times (Fintype.card K) (inflate (Fiber K) (multiple L)))
      (D * Real.sqrt (Fintype.card K)) := by sorry

/-- Uniform duplication preserves the operator error after degree normalization.
See `lem:inflation`. -/
theorem inflation (V C : Type) [Fintype V] [Fintype C] [Nonempty C]
    (H R : Kernel V) (δ : ℝ) (hδ : 0 ≤ δ) (h : Near H R δ) :
    Near (inflate C H) (inflate C R) δ := by sorry

/-- Fractional cuts of a uniformly duplicated loopless kernel can be rounded on the base.
See `lem:blockCut`. -/
theorem blockCut (V C : Type) [Fintype V] [Fintype C] [Nonempty C]
    (H : Kernel V) (hH : ∀ i, H i i = 0) (γ : ℝ) (h : CutBound H γ) :
    CutBound (inflate C H) γ := by sorry

end DisjointDensityChallenge
