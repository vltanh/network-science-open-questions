module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace RankTilt

/-- Density difference for simultaneous swaps. -/
def mixed {V : Type} (σ τ : Equiv.Perm V) (w : V → ℝ) (x : V) : ℝ :=
  w x - w (σ x) - w (τ x) + w (σ (τ x))

end RankTilt
-- END SHARED DEFINITIONS

open RankTilt
open scoped Classical

namespace RankTiltChallenge

theorem product {V I : Type} [Fintype V] (s : Finset I)
    (w : V → ℝ) (y : I → V → ℝ) (a : I → ℝ)
    (h : ∀ u ∈ s.powerset, ∑ v, w v * ∏ i ∈ u, y i v ≤ ∏ i ∈ u, a i) :
    ∑ v, w v * ∏ i ∈ s, (1 + y i v) ≤ ∏ i ∈ s, (1 + a i) := by sorry

theorem difference {V : Type} [Fintype V] (σ τ : Equiv.Perm V) (w F : V → ℝ)
    (hs : ∀ x, F (σ x) = -F x) (ht : ∀ x, F (τ x) = -F x) :
    ∑ x, F x * mixed σ τ w x = 4 * ∑ x, F x * w x := by sorry

theorem increment (x y : ℝ) (h : y ≤ x) :
    Real.exp x - Real.exp y ≤ Real.exp x * (x-y) := by sorry

theorem corners (x y z w : ℝ) (hy : y ≤ x) (hz : z ≤ x) (hw : w ≤ x) :
    |Real.exp x - Real.exp y - Real.exp z + Real.exp w| ≤
      Real.exp x * ((x-y)*(x-z) + |x-y-z+w|) := by sorry

theorem centered (p x y z : ℝ) :
    (p+x)*(p+y)*(p+z) =
      p^3 + p^2*(x+y+z) + p*(x*y+x*z+y*z) + x*y*z := by sorry

theorem cover {V : Type} (s : Finset V) (g : V → ℝ) (D R : ℝ)
    (hg : ∀ i ∈ s, 0 < g i) (hD : ∑ i ∈ s, g i ≤ D)
    (hR : ∑ i ∈ s, 1 / g i ≤ R) :
    (s.card : ℝ)^2 ≤ R * D := by sorry

theorem normalize {V : Type} [Fintype V] [Nonempty V] (w : V → ℝ) (u C : ℝ)
    (hu : 0 < u) (hC : 0 < C) (h : ∀ v, u ≤ w v ∧ w v ≤ C*u) (x : V) :
    1/C ≤ Fintype.card V * w x / (∑ i, w i) ∧ Fintype.card V * w x / (∑ i, w i) ≤ C := by sorry

end RankTiltChallenge
