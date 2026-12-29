module

public import FiberBound.TreeDefs
public import FiberBound.BondDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

open FiberBound

namespace FiberBoundChallenge

/-- Finite clusters and finite partitions give the same supremum.
Completing a partition opens all bonds within each cell. -/
theorem completion {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) :
    lawScores R e ⊆ bondScores R e S ∧
      ∀ b ∈ bondScores R e S, ∃ c ∈ lawScores R e, b ≤ c := by sorry

/-- The extremum cannot be attained by an invariant finite-cluster law. -/
theorem nonattainment {G V : Type} [Group G] [Countable V] [Infinite V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (b : ℝ) (hb : b ∈ bondScores R e S) :
    ∃ c ∈ bondScores R e S, b < c := by sorry

/-- Relation of the finite threshold to the edge-isoperimetric constant. -/
theorem isoperimetry {G V : Type} [Group G] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (a : ℝ) :
    IsLUB (finiteScores R) a ↔ IsGLB (boundaryRatios e S) (S.card-a) := by sorry

/-- A degree-four negative answer to the sharpness question of Benjamini, Lyons,
Peres and Schramm. -/
theorem degreeFour :
    ∃ (V G : Type) (_ : Countable V) (_ : Infinite V) (_ : Group G)
      (R : V → V → Prop) (e : G ≃ V) (S : Finset G), cayley R e S ∧ S.card = 4 ∧
      IsGLB (boundaryRatios e S) (4/5) ∧ IsLUB (finiteScores R) (16/5) ∧
      IsLUB (bondScores R e S) (28/9) ∧ 28/9 ∉ bondScores R e S ∧
      28/9 < (S.card:ℝ) - 4/5 := by sorry

end FiberBoundChallenge
