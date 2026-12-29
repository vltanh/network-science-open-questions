module

public import FiberBound.TreeDefs
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
open Finset
open scoped Classical
noncomputable section

open FiberBound

namespace FiberBoundChallenge

/-- Sharpness along the lower boundary of the normalized threshold region. -/
theorem sharpEnvelope (x ε : ℝ) (hx : 0 < x) (hx' : x < 1) (hε : 0 < ε) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
      IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ a < S.card ∧
      |a/S.card-x| < ε ∧ |b/S.card-x/(2-x)| < ε := by sorry

/-- The limit region of the degree-normalized finite and invariant thresholds. -/
theorem closedRegion (x y : ℝ) :
    (0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x) ↔
    ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ),
      ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
        (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
        IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ a < S.card ∧
        |a/S.card-x| < ε ∧ |b/S.card-y| < ε := by sorry

/-- The discrepancy divided by the degree can approach its universal upper bound. -/
theorem sharpDiscrepancy (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧
      (3-2*Real.sqrt 2-ε)*S.card < a-b := by sorry

end FiberBoundChallenge
