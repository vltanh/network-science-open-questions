module

public import FiberBound.TreeDefs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

open FiberBound

namespace FiberBoundChallenge

/-- Quantitative comparison at any finite score. The scale controls the event
that a sampled cell has no internal edge at the root. -/
theorem isolatedBound {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (t : ℝ) (ht : t ∈ finiteScores R) (u : ℝ) (hu : 0 ≤ u) :
    ∃ b ∈ lawScores R e, S.card * t / (2*S.card-t) +
      Real.exp (-u) * (1-S.card*Real.exp (-u*(1-t/S.card))) / 4 ≤ b := by sorry

/-- A strict lower bound on each nonamenable graph. -/
theorem strictBound {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (lawScores R e) b)
    (had : a < S.card) :
    S.card * a / (2*S.card-a) + Real.exp (-Real.log (2*S.card) / (1-a/S.card)) / 8 ≤ b ∧
      S.card * a / (2*S.card-a) < b ∧ a-b < (3-2*Real.sqrt 2)*S.card := by sorry

end FiberBoundChallenge
