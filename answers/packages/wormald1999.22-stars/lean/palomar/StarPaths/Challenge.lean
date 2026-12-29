module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Sum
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
namespace StarPaths

/-- Unnormalized law of an ordered list of directed cycle lengths. -/
def cycleWeight (s : Finset ℕ) (k : ℕ → ℝ) : ℝ := ∏ i ∈ s, (2*k i)⁻¹

/-- Mass of a test event under an array of point weights. -/
def mass {Ω : Type} (p : Ω → ℝ) (A : Finset Ω) : ℝ := ∑ x ∈ A, p x

/-- Mutual contiguity for finite arrays of probabilities. -/
def contiguous {Ω : ℕ → Type} (p q : ∀ n, Ω n → ℝ) : Prop :=
  ∀ A : ∀ n, Finset (Ω n),
    Filter.Tendsto (fun n => mass (p n) (A n)) Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => mass (q n) (A n)) Filter.atTop (nhds 0)

end StarPaths
-- END SHARED DEFINITIONS

open StarPaths
open scoped Classical

namespace StarPathsChallenge

theorem depletion (y : ℝ) (h : y ≤ 1) :
    -1 + 2*y - 2*y/(2-y) ≤ -(1/2) := by sorry

theorem available (j : ℕ) (h : 3 ≤ j) (hn : j ≠ 4) :
    ∃ a b c : ℕ, j = 3*a + 5*b + 7*c := by sorry

theorem changeWeight (s : Finset ℕ) (j k : ℕ → ℝ)
    (h : ∀ i ∈ s, j i ≠ 0) :
    cycleWeight s k = cycleWeight s j * ∏ i ∈ s, j i / k i := by sorry

theorem hitWeight {V : Type} (s : Finset V) (p k : V → ℝ) (j μ η : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (h : ∑ i ∈ s, p i ≤ 1)
    (hh : 1-η ≤ μ*(∑ i ∈ s, p i))
    (hk : ∀ i ∈ s, 0 < k i)
    (he : ∀ i ∈ s, μ*k i - j ≤ η*k i) (hn : 0 ≤ η) :
    1-2*η ≤ ∑ i ∈ s, p i * (j / k i) := by sorry

theorem iteration (Z e r : ℕ → ℝ) (n : ℕ) (hz : 0 ≤ Z 0)
    (he : ∀ i < n, 0 ≤ e i ∧ e i ≤ 1) (hr : ∀ i < n, 0 ≤ r i)
    (h : ∀ i < n, (1-e i)*Z i - r i ≤ Z (i+1)) :
    (1-∑ i ∈ range n, e i)*Z 0 - ∑ i ∈ range n, r i ≤ Z n := by sorry

theorem closure (c : ℕ) (j b₁ γ : ℝ) :
    ∑ r ∈ range (c+1), (2*j*γ)^r * b₁^(c-r) * (c.choose r : ℝ) =
      (b₁+2*j*γ)^c := by sorry

theorem pointComparison {V : Type} [Fintype V] (p q w : V → ℝ) (C ε : ℝ)
    (hp : mass p univ = 1) (hw : 1-ε ≤ mass w univ)
    (hl : ∀ x, w x ≤ p x) (hu : ∀ x, w x ≤ C*q x)
    (A : Finset V) : mass p A ≤ C * mass q A + ε := by sorry

theorem transfer {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
    (p q : ∀ n, Ω n → ℝ)
    (hp : ∀ n, mass (p n) univ = 1) (hq : ∀ n, mass (q n) univ = 1)
    (hn : ∀ n x, 0 ≤ p n x ∧ 0 ≤ q n x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᶠ n in Filter.atTop,
      ∃ w v : Ω n → ℝ, 1-ε ≤ mass w univ ∧ 1-ε ≤ mass v univ ∧
        (∀ x, w x ≤ p n x) ∧ (∀ x, w x ≤ C*q n x) ∧
        (∀ x, v x ≤ q n x) ∧ (∀ x, v x ≤ C*p n x)) :
    contiguous p q := by sorry

end StarPathsChallenge
