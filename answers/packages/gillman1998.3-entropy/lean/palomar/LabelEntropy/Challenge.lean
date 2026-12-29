module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace LabelEntropy

def width (L : ℝ) (j : ℕ) : ℝ := L * 2 ^ j

variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

def pooled (s : ℕ → I → E) (L : ℝ) (j : ℕ) : E :=
  (width L j)⁻¹ • ∑ i, s j i

def discrepancy (s : ℕ → I → E) (σ : ℕ → Equiv.Perm I) (j : ℕ) : E :=
  ∑ i, (s j i + s j (σ j i) - s (j+1) i)

end LabelEntropy
-- END SHARED DEFINITIONS

open LabelEntropy
open scoped Classical

namespace LabelEntropyChallenge

theorem interfaceMoment {X Y : Type} [Fintype X] [Fintype Y]
    (p : X → Y → ℝ) (a : X → ℝ) (b c : Y → ℝ)
    (hp : ∀ x y, 0 ≤ p x y) (ha : ∀ x, 0 < a x) (hb : ∀ y, 0 < b y)
    (hu : ∑ x, a x = 1) (hv : ∑ y, b y = 1) (hy : ∀ y, ∑ x, p x y = b y)
    (hc : ∀ x y, p x y ≤ a x * c y) :
    ∑ y, ∑ x, p x y * Real.exp |Real.log (p x y) - Real.log (a x * b y)| ≤
      (∑ y, c y) + 1 := by sorry

theorem secondMoment {X : Type} [Fintype X] (p f : X → ℝ) (L : ℝ)
    (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1) (hl : 1 ≤ L)
    (he : ∑ x, p x * Real.exp |f x| ≤ Real.exp L) :
    ∑ x, p x * f x ^ 2 ≤ 16 * L ^ 2 := by sorry

theorem moving (n : ℕ) (v k R : ℝ) (c : ℕ → ℝ)
    (hh : ∀ j < n, ∑ i ∈ range j, c i ≤ (k - 1 + 2 * R) * v) (hv : 0 ≤ v) :
    n * v + 2 * ∑ i ∈ range n, ((n : ℝ) - 1 - i) * c i ≤ n * (2 * k + 4 * R) * v := by sorry

theorem scaleBound (N L R : ℝ) (j : ℕ) (hL : 0 < L) (hR : 0 ≤ R)
    (hk : width L j ≤ N) :
    4 * L * Real.sqrt (N * (4 * width L j + 4 * R)) + 8 * width L j * L ≤
      16 * width L j * Real.sqrt (N * (L + R)) * (3 / 4 : ℝ) ^ j := by sorry

theorem dyadic {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ → I → E) (σ : ℕ → Equiv.Perm I) (N L R : ℝ) (J : ℕ) (u : E)
    (hL : 0 < L) (hR : 0 ≤ R) (hn : 0 < N)
    (hbase : ‖pooled s L 0‖ ≤ 16 * Real.sqrt (N * (L + R)))
    (hend : ‖u - pooled s L J‖ ≤ 4 * Real.sqrt (N * (L + R)))
    (hwidth : ∀ j < J, width L j ≤ N)
    (hdef : ∀ j < J, ‖discrepancy s σ j‖ ≤
      4 * L * Real.sqrt (N * (4 * width L j + 4 * R)) + 8 * width L j * L) :
    ‖u‖ ≤ 52 * Real.sqrt (N * (L + R)) := by sorry

theorem codeRegret {X : Type} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (hm : ∑ x, q x ≤ 1) :
    ∑ x, p x * |Real.log (p x) - Real.log (q x)| ≤
      (∑ x, p x * (Real.log (p x) - Real.log (q x))) + 2 := by sorry

theorem majority {X : Type} [Fintype X] (p : X → ℝ) (b : ℕ) (bad : X → Finset (Fin b))
    (hp : ∀ x, 0 ≤ p x)
    (h : ∀ S : Finset (Fin b), (∑ x, if S ⊆ bad x then p x else 0) ≤ (1 / 16 : ℝ) ^ S.card) :
    (∑ x, if b ≤ 2 * (bad x).card then p x else 0) ≤ (1 / 2 : ℝ) ^ b := by sorry

end LabelEntropyChallenge
