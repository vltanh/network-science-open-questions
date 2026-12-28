module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Spectral separation for induced walk graphs

The statements concern a pair of real phases related by a matrix
dominated by a mixing operator. Further bounds control survival
and first visits from estimates on the mean and centered parts.
The spectral bound includes complex modes with a real phase of
both signs. The walk graph applications are manuscript arguments.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace HigherBlocks

variable {V : Type} [Fintype V]

/-- A nonnegative probability weight on a finite state space. -/
def probability (p : V → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- Expectation in the weight p. -/
def av (p x : V → ℝ) := ∑ i, p i * x i

/-- Squared norm in the weight p. -/
def en (p x : V → ℝ) := ∑ i, p i * (x i)^2

/-- The mass of the positive support. -/
def mass (p x : V → ℝ) := ∑ i, if 0 < x i then p i else 0

/-- The positive part. -/
def up (x : V → ℝ) (i : V) := max (x i) 0

/-- Product of the squared norms of the two sign parts. -/
def balance (p x : V → ℝ) := en p (up x) * en p (up (-x))

/-- Support bound from the mean and the centered norm. -/
def cap (p : V → ℝ) (β : ℝ) (x : V → ℝ) := β + (1-β) * mass p x

/-- Matrix action on real functions. -/
def act (T : V → V → ℝ) (x : V → ℝ) (i : V) := ∑ j, T i j * x j

/-- Pairing of x with T applied to y. -/
def form (p : V → ℝ) (T : V → V → ℝ) (x y : V → ℝ) :=
  ∑ i, p i * x i * act T y i

/-- Entrywise domination by a nonnegative matrix. -/
def below (C T : V → V → ℝ) := ∀ i j, 0 ≤ C i j ∧ C i j ≤ T i j

/-- Squared covariance bound with respect to p. -/
def mixes (p : V → ℝ) (T : V → V → ℝ) (β : ℝ) :=
  ∀ x y, (form p T x y - av p x * av p y)^2 ≤
    β^2 * (en p x - (av p x)^2) * (en p y - (av p y)^2)

end HigherBlocks

open HigherBlocks

namespace HigherBlocksChallenge

theorem support {V : Type} [Fintype V] (p x : V → ℝ) (hp : probability p) :
    av p (up x) ^ 2 ≤ mass p x * en p (up x) := by sorry

theorem ellipse (a b u v z β : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ β)
    (hz : (z-a*b)^2 ≤ β^2 * u * v) :
    z^2 ≤ (a^2 + β*u) * (b^2 + β*v) := by sorry

theorem mixingBound {V : Type} [Fintype V] (p : V → ℝ) (T : V → V → ℝ)
    (β : ℝ) (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hm : mixes p T β) (x y : V → ℝ) :
    (form p T (up y) (up x))^2 ≤
      (cap p β y * en p (up y)) * (cap p β x * en p (up x)) := by sorry

theorem phase {V : Type} [Fintype V] (p : V → ℝ) (T C : V → V → ℝ)
    (β r : ℝ) (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hm : mixes p T β) (hc : below C T) (hr : 0 ≤ r)
    (x y : V → ℝ) (he : ∀ i, r * y i = act C x i) :
    r^2 * en p (up y) ≤ cap p β y * cap p β x * en p (up x) := by sorry

theorem splitCap {V : Type} [Fintype V] (p x : V → ℝ) (β : ℝ)
    (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1) :
    cap p β x * cap p β (-x) ≤ ((1+β)/2)^2 := by sorry

theorem separation {V : Type} [Fintype V] (p : V → ℝ) (T C : V → V → ℝ)
    (β r : ℝ) (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hm : mixes p T β) (hc : below C T) (hr : 0 ≤ r)
    (x y : V → ℝ) (he : ∀ i, r * y i = act C x i)
    (hy : 0 < balance p y) (hx : balance p x ≤ balance p y) :
    r ≤ (1+β)/2 := by sorry

theorem complexMode {V : Type} [Fintype V] (p : V → ℝ) (T C : V → V → ℝ)
    (β : ℝ) (hp : probability p) (hb : 0 ≤ β) (hu : β ≤ 1)
    (hm : mixes p T β) (hc : below C T) (μ : ℂ) (z : V → ℂ)
    (he : ∀ i, (∑ j, (C i j : ℂ) * z j) = μ * z i)
    (hz : ∃ w : ℂ, ‖w‖ = 1 ∧ 0 < balance p (fun i => (w * z i).re)) :
    ‖μ‖ ≤ (1+β)/2 := by sorry

theorem compression {V : Type} [Fintype V] (p : V → ℝ) (T C : V → V → ℝ)
    (β : ℝ) (hp : probability p) (hc : below C T) (x y : V → ℝ)
    (hm : |form p T x y| ≤ β)
    (hn : form p T (fun i => |x i|) (fun i => |y i|) ≤ 1) :
    |form p C x y| ≤ (1+β)/2 := by sorry

theorem survival (a b : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t) (hu : t^2 ≤ 1/256)
    (ha : a 0 = 1) (hb : b 0 = 0)
    (hc : ∀ j, (1-t^2)*a j - t*b j ≤ a (j+1))
    (hd : ∀ j, b (j+1) ≤ t*a j + 3/4*b j) (k : ℕ) :
    (1-6*t^2)^k ≤ a k ∧ b k ≤ 5*t*a k := by sorry

theorem perron (m : ℕ) (ρ δ : ℝ) (hm : 0 < m) (hr : 0 ≤ ρ) (hu : ρ ≤ 1)
    (hd : 0 ≤ δ) (he : (m:ℝ)*δ ≤ 1/256) (hb : 1-6*m*δ ≤ ρ^m) :
    19/20 ≤ ρ^m ∧ 1-ρ ≤ 7*δ := by sorry

theorem iterate (x : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hx : ∀ i, x (i+1) ≤ 3/4*x i + b) (j : ℕ) :
    x j ≤ (3/4)^j * x 0 + 4*b := by sorry

theorem firstVisit (x : ℕ → ℝ) (t v δ ρ h : ℝ) (j k : ℕ)
    (ht : 0 ≤ t) (hd : 0 ≤ δ)
    (hr : 0 ≤ ρ) (hu : ρ ≤ 1) (hp : 1-ρ ≤ 7*δ)
    (h0 : x 0 ≤ v) (hx : ∀ i, x (i+1) ≤ 3/4*x i + t*δ)
    (hc : |ρ^k * (1-ρ) - h| ≤ 5*t*x j) :
    |1-ρ-h| ≤ 5*t*v*(3/4)^j + 20*t^2*δ + 49*k*δ^2 := by sorry

end HigherBlocksChallenge
