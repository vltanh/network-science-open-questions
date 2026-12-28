module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace RangeTail

variable {V : Type}

def Z (p : ℕ → ℝ) (t : ℕ) : ℝ := ∏ i ∈ range t, (1 - p i)

def H (p : ℕ → ℝ) (η : ℝ) (t : ℕ) : ℝ :=
  if η < Z p t then 1 / Z p (t+1) else 0

def weight (p : ℕ → ℝ) (a : ℝ) (m : ℕ) : ℝ :=
  ∏ i ∈ range m, (1 - a * p i)

/-- The discovery increment at index i refers to observation i+1. -/
def deviation (p B Y : ℕ → ℝ) (η : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, H p η i * (Y i - p i * B i)

def loss (p U B Y : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, (U i - U (i+1) - Y i + p i * (B i - U i))

def test (p : V → ℕ → ℝ) (b : ℝ) (s : Finset ℕ) (v : V) : ℝ :=
  ∏ i ∈ s, (1 - p v i / b)

def score [Fintype V] (M w : V → ℝ) : ℝ := ∑ v, w v * M v

def mixed (a : ℝ) (f : ℕ → V → ℝ) (s : Finset ℕ) (v : V) : ℝ :=
  ∏ i ∈ s, (1 - a + a * f i v)

/-- Exponential lower envelope for the total product weight. -/
def profile (N m : ℕ) (a b : ℝ) : ℝ :=
  N * Real.exp (-(a / (1 - a * b)) * m / N)

end RangeTail
-- END SHARED DEFINITIONS

open RangeTail
open scoped Classical

namespace RangeTailChallenge

theorem concentration {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (m : ℕ) (d x : ℝ) (hm : 0 < m) (hd : 0 < d) (hx : 0 ≤ x)
    (hn : ∀ ω, 0 ≤ μ ω) (ht : ∑ ω, μ ω = 1) (hb : ∀ i < m, ∀ ω, |X i ω| ≤ d)
    (hc : ∀ i < m, ∀ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) →
      (∀ u v, (∀ j < i, X j u = X j v) → w u = w v) →
      ∑ ω, μ ω * w ω * X i ω ≤ 0) :
    (∑ ω ∈ univ.filter (fun ω => x ≤ ∑ i ∈ range m, X i ω), μ ω) ≤
      Real.exp (-(x ^ 2) / (2 * m * d ^ 2)) := by sorry

theorem mass_charge (ρ b a d x y z : ℝ) (hr : 0 < ρ) (hb : 0 < b)
    (ha : ρ ≤ a) (hd : 0 ≤ d) (hu : d * ρ ≤ 1) (hx : b < x)
    (hy : 0 ≤ y) (hxy : x * y ≤ (ρ * b / 2)^2) :
    z ≤ 3 * |z - a * x| + 2 * |z - d * y| := by sorry

theorem choose_scale {I V : Type} [Fintype I] [Fintype V] (D : I → V → ℝ)
    (w : I → ℝ) (B r : ℝ) (hd : ∀ i v, 0 ≤ D i v)
    (hB : ∀ v, ∑ i, D i v ≤ B) (hw : ∀ i, 0 < w i)
    (hr : (Fintype.card V : ℝ) * B < r * ∑ i, w i) :
    ∃ i, ((univ.filter fun v => w i < D i v).card : ℝ) ≤ r := by sorry

theorem weight_power (p : ℕ → ℝ) (m : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (hp : ∀ i < m, 0 ≤ p i ∧ a * p i < 1) :
    0 < weight p a m ∧ weight p a m ≤ (Z p m) ^ a := by sorry

theorem survival (p U B Y : ℕ → ℝ) (m : ℕ) (a η : ℝ)
    (ha : 1 ≤ a) (he : 0 < η) (hp : ∀ i < m, 0 ≤ p i ∧ a * p i < 1)
    (h0 : U 0 = 1) (hU : ∀ i ≤ m, 0 ≤ U i ∧ U i ≤ 1)
    (hB : ∀ i < m, U i ≤ B i) (hY : ∀ i < m, Y i ≤ U i - U (i+1)) :
    weight p a m ≤ U m + η ^ (a - 1) + loss p U B Y m +
      weight p a m * deviation p B Y η m := by sorry

theorem profile_le {V : Type} [Fintype V] (p : V → ℕ → ℝ) (m : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a * b < 1)
    (hp : ∀ v, ∀ i < m, 0 ≤ p v i ∧ p v i ≤ b)
    (hm : ∀ i < m, ∑ v, p v i ≤ 1) :
    profile (Fintype.card V) m a b ≤ ∑ v, weight (p v) a m := by sorry

theorem thinning {V : Type} [Fintype V] (f : ℕ → V → ℝ) (M : V → ℝ)
    (s : Finset ℕ) (q c : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    ∃ u ⊆ s, score M (mixed q f s) - c * q * s.card ≤
      score M (fun v => ∏ i ∈ u, f i v) - c * u.card := by sorry

theorem sparse_test {V : Type} [Fintype V] (p : V → ℕ → ℝ) (M : V → ℝ)
    (m : ℕ) (a b c r K : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a * b < 1)
    (hc : 0 < c) (hr : 0 ≤ r)
    (hp : ∀ v, ∀ i < m, 0 ≤ p v i ∧ p v i ≤ b)
    (hM : ∀ w : V → ℝ, (∀ v, 0 ≤ w v ∧ w v ≤ 1) → score M w ≤ K)
    (h : r + c * (a * b) * m < score M (fun v => weight (p v) a m)) :
    ∃ u ⊆ range m, (u.card : ℝ) ≤ K / c ∧ r < score M (test p b u) := by sorry

theorem certificate {V : Type} [Fintype V] (p U B Y : V → ℕ → ℝ) (m : ℕ)
    (a b η c r K : ℝ) (ha : 1 ≤ a) (hb : 0 < b) (hab : a * b < 1)
    (he : 0 < η) (hc : 0 < c) (hr : 0 ≤ r)
    (hp : ∀ v, ∀ i < m, 0 ≤ p v i ∧ p v i ≤ b)
    (hm : ∀ i < m, ∑ v, p v i ≤ 1)
    (h0 : ∀ v, U v 0 = 1) (hU : ∀ v, ∀ i ≤ m, 0 ≤ U v i ∧ U v i ≤ 1)
    (hB : ∀ v, ∀ i < m, U v i ≤ B v i)
    (hY : ∀ v, ∀ i < m, Y v i ≤ U v i - U v (i+1))
    (hM : ∀ w : V → ℝ, (∀ v, 0 ≤ w v ∧ w v ≤ 1) →
      score (fun v => deviation (p v) (B v) (Y v) η m) w ≤ K)
    (h : (∑ v, U v m) + Fintype.card V * η ^ (a - 1) +
      (∑ v, loss (p v) (U v) (B v) (Y v) m) + r + c * (a * b) * m <
      profile (Fintype.card V) m a b) :
    ∃ u ⊆ range m, (u.card : ℝ) ≤ K / c ∧
      r < score (fun v => deviation (p v) (B v) (Y v) η m) (test p b u) := by sorry

end RangeTailChallenge
