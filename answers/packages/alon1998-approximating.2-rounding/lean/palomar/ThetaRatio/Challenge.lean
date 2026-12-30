module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Filter
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaRatio

/-- A finite rounding law. Sizes are divided by the cutoff and ordered edge
counts by its square. The penalty is the squared Gaussian threshold divided
by the coloring parameter minus two. -/
structure RoundLaw (q F B H : ℝ) where
  n : ℕ
  p : Fin n → ℝ
  s : Fin n → ℝ
  e : Fin n → ℝ
  penalty : ℝ
  mass : ∀ i, 0 ≤ p i
  norm : ∑ i, p i = 1
  size : ∑ i, p i * s i = 2
  edges : ∀ i, 0 ≤ e i
  density : ∀ i, 1 ≤ s i → Real.exp (-H - 9) * (s i)^2 / 2 ≤ e i
  upper : ∑ i, p i * e i ≤ Real.exp (B - F - penalty + 3)
  tail : 2 * F ≤ (q - 2) * penalty + 2 * H + 16 * q

/-- At each integral coloring parameter either the order is small or a
finite rounding law is supplied. -/
def profile (F H : ℕ → ℝ) (Q : ℕ) : Prop :=
  F 2 ≤ H 2 + 10 ∧
  ∀ q : ℕ, 3 ≤ q → q ≤ Q →
    0 ≤ H q ∧
    ((q : ℝ) - 1) * (H (q-1) - H q) ≤ 2 ∧
    (F q ≤ H q + 6 * q ∨ Nonempty (RoundLaw q (F q) (F (q-1)) (H q)))

end ThetaRatio

open ThetaRatio
open scoped Classical

namespace ThetaRatioChallenge

theorem gaussianBarrier (x y t r : ℝ) (ht : 0 ≤ t) (hx : t ≤ x)
    (hy : t ≤ y) (hr : 0 ≤ r) :
    2 * r * t^2 * (1 + r) ≤ r^2 * (x^2 + y^2) + 2 * r * x * y := by sorry

theorem densityTest (q a T E z : ℝ) (hq : 0 < q) (ha : 0 < a)
    (ht : 0 ≤ T) (he : E ≤ T) (hz : z ≤ T + E + 9) :
    30 * (q / (4096 * a * (1 + T))) * z * a < 4 * q := by sorry

theorem edgeMass {n : ℕ} (p s e : Fin n → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hs : ∑ i, p i * s i = 2) (he : ∀ i, 0 ≤ e i)
    (h : ∀ i, 1 ≤ s i → d * (s i)^2 / 2 ≤ e i) :
    d ≤ ∑ i, p i * e i := by sorry

theorem penaltyBound (F H T Z q y r : ℝ) (hq : 3 ≤ q) (hy : y ≤ q)
    (ht : T ≤ H) (hz : Z ≤ H - T + 2 * q)
    (h : 2 * F ≤ (q - 2) * r + 2 * (T + y + 4 * q) + Z + 12) :
    2 * F ≤ (q - 2) * r + 2 * H + 16 * q := by sorry

theorem roundStep (q F B H : ℝ) (hq : 3 ≤ q)
    (w : RoundLaw q F B H) :
    q * F ≤ (q - 2) * B + q * (H + 28) := by sorry

theorem orderBound (F H : ℕ → ℝ) (Q : ℕ) (hq : 2 ≤ Q) (hp : profile F H Q) :
    3 * F Q ≤ ((Q : ℝ) + 1) * (H Q + 30) := by sorry

theorem highScores {n : ℕ} (x : Fin n → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hu : ∀ i, x i ≤ 1) :
    ∑ i, x i ≤ n * c + ((univ.filter (fun i => c ≤ x i)).card : ℝ) := by sorry

theorem handleBound {n : ℕ} (x : Fin n → ℝ) (F H : ℕ → ℝ) (L W : ℝ) (Q : ℕ)
    (hx : ∀ i, x i ≤ 1) (hn : Real.exp L = n) (hl : 0 < L) (hw : 0 < W)
    (hw2 : W^2 ≤ 3 * L) (hwlog : W * Real.log L ≤ 4 * L)
    (hq : 2 ≤ Q) (hlow : 3 * L ≤ Q * W) (hupp : (Q : ℝ) * W ≤ 3 * L + W)
    (hp : profile F H Q) (hh : H Q + 30 ≤ W - 20)
    (hs : ((univ.filter (fun i => 1 / (Q : ℝ) ≤ x i)).card : ℝ) ≤ Real.exp (F Q)) :
    3 * L * (∑ i, x i) ≤ n * (W + 3) := by sorry

end ThetaRatioChallenge
