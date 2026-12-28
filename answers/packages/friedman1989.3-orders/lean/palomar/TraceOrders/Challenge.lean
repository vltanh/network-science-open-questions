module

public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-!
# Sharp orders in a trace expansion

Finite rank bounds and tail sums support the coefficient estimates.
Sampling the expansion at exponentially growing sizes gives a necessary
and sufficient test in terms of the rates of the individual coefficients.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace TraceOrders

/-- The Taylor polynomial multiplied by n^r. -/
def scaled (r : ℕ) (A : ℕ → ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ i ∈ range r, A i k * (n : ℝ)^(r - i)

/-- Evaluation of polynomials at nonnegative integral lengths. -/
def values (P : ℕ → Polynomial ℝ) (i k : ℕ) : ℝ :=
  (P i).eval (k : ℝ)

/-- A uniform aggregate expansion. The data T are multiplied by n^r. -/
def Fits (r : ℕ) (s : ℝ) (T : ℕ → ℕ → ℝ) (P : ℕ → Polynomial ℝ) : Prop :=
  ∃ (D : ℝ) (h : ℕ), 0 ≤ D ∧ ∀ n k : ℕ, 0 < n → 0 < k →
    |T n k - scaled r (values P) n k| ≤ D * (k : ℝ)^h * (1 + (n : ℝ)^r / s^k)

/-- Fixed-length Taylor data with polynomial control of the remainder. -/
def Taylor (r : ℕ) (T A : ℕ → ℕ → ℝ) (C : ℝ) (h : ℕ) : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → |T n k - scaled r A n k| ≤ C * (k : ℝ)^h

/-- A rate above the square-root scale carries a positive lower bound. -/
def Detects (q : ℕ) (f : ℕ → ℝ) (w b : ℝ) : Prop :=
  1 < (q : ℝ) * b^2 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, δ * b^k ≤ |f k - w|

/-- The size and length used to distinguish successive powers of the size. -/
def sizeAt (q a t : ℕ) : ℕ := a * q^t
def lengthAt (r t : ℕ) : ℕ := 2 * r * t

end TraceOrders

open TraceOrders

namespace TraceOrdersChallenge

theorem freeSegments (q β H : ℝ) (k e : ℕ) (he : 2*e ≤ k)
    (hq : 0 ≤ q) (hb : 0 ≤ β) (hB : β ≤ H) (hQ : q ≤ H^2) :
    q^e * β^(k-2*e) ≤ H^k := by sorry

theorem loopRates (x : ℝ) (hx : 2 < x) (h : x^3 - x^2 - x - 3 = 0) :
    21/10 < x ∧ x < 11/5 ∧ 3^4 < x^6 ∧ x^4 < 3^3 := by sorry

theorem tailSum (q s : ℝ) (hs : 0 < s) (hq : q < s^2) (n : ℕ) :
    1 + ∑ j ∈ range n, (q-1) / s^2 * (q / s^2)^j =
      (s^2 - 1 - (q-1) * (q / s^2)^n) / (s^2 - q) := by sorry

theorem separation (r : ℕ) (I : Finset ℕ) (i : ℕ)
    (hi : i ∈ I) (hr : ∀ j ∈ I, j ≤ r) (X : ℕ → ℕ → ℝ)
    (hX : ∀ a : ℕ, 0 < a → Tendsto
        (fun t => ∑ j ∈ I, X j t * (a : ℝ)^(r-j)) atTop (𝓝 0)) :
    Tendsto (X i) atTop (𝓝 0) := by sorry

theorem sampling (r q i : ℕ) (s C z : ℝ) (h : ℕ)
    (T A : ℕ → ℕ → ℝ) (P : ℕ → Polynomial ℝ)
    (hi : i < r) (hq : 1 < q) (hs : s^2 = (q : ℝ))
    (hz : 0 < z) (hz' : z < 1) (hT : Taylor r T A C h) (hP : Fits r s T P) :
    Tendsto (fun t : ℕ => (A i (lengthAt r t) - values P i (lengthAt r t)) *
      ((q : ℝ)^(r-i) * z)^t) atTop (𝓝 0) := by sorry

theorem necessary (r q i : ℕ) (s C w b : ℝ) (h : ℕ)
    (T A : ℕ → ℕ → ℝ) (P : ℕ → Polynomial ℝ)
    (hi : i < r) (hq : 1 < q) (hs : s^2 = (q : ℝ))
    (hT : Taylor r T A C h) (hP : Fits r s T P)
    (hA : Tendsto (A i) atTop (𝓝 w)) (hd : Detects q (A i) w b) :
    P i = Polynomial.C w ∧ b^(2*r) * (q : ℝ)^(r-i) ≤ 1 := by sorry

theorem absorption (r q i n k : ℕ) (b s : ℝ) (hr : 0 < r) (hi : i ≤ r)
    (hb : 0 ≤ b) (hs : 0 < s) (hq : s^2 = (q : ℝ))
    (h : b^(2*r) * (q : ℝ)^(r-i) ≤ 1) :
    b^k * (n : ℝ)^(r-i) ≤ max 1 ((n : ℝ)^r / s^k) := by sorry

theorem sufficient (r q : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (P : ℕ → Polynomial ℝ) (b : ℕ → ℝ)
    (hr : 0 < r) (hs : 0 < s) (hq : s^2 = (q : ℝ))
    (hc : 0 ≤ C) (hT : Taylor r T A C h)
    (hb : ∀ i < r, 0 ≤ b i)
    (hRate : ∀ i < r, ∀ k : ℕ, 0 < k →
      |A i k - values P i k| ≤ C * (k : ℝ)^h * b i ^ k)
    (hTest : ∀ i < r, b i ^ (2*r) * (q : ℝ)^(r-i) ≤ 1) :
    Fits r s T P := by sorry

theorem sharp (r q : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (P : ℕ → Polynomial ℝ) (w b : ℕ → ℝ)
    (hr : 0 < r) (hq : 1 < q) (hs : 0 < s) (he : s^2 = (q : ℝ))
    (hc : 0 ≤ C) (hT : Taylor r T A C h)
    (hb : ∀ i < r, 0 ≤ b i) (hdecay : ∀ i < r, b i < 1)
    (hRate : ∀ i < r, ∀ k : ℕ, 0 < k →
      |A i k - w i| ≤ C * (k : ℝ)^h * b i ^ k)
    (hDetect : ∀ i < r, Detects q (A i) (w i) (b i)) :
    Fits r s T P ↔ ∀ i < r, P i = Polynomial.C (w i) ∧
      b i ^ (2*r) * (q : ℝ)^(r-i) ≤ 1 := by sorry

theorem criterion (q r i : ℕ) (x : ℝ) (hq : 0 < q) (hi : i ≤ r) :
    (x / (q : ℝ))^(2*r) * (q : ℝ)^(r-i) ≤ 1 ↔ x^(2*r) ≤ (q : ℝ)^(r+i) := by sorry

theorem uniformBound (r q i n k : ℕ) (a b s : ℝ) (hr : 0 < r) (hi : i ≤ r)
    (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) (hq : s^2 = (q : ℝ))
    (h : b^(2*r) * (q : ℝ)^(r-i) ≤ 1)
    (hc : (b^(4*r) * (q : ℝ)^(2*r-i) ≤ 1 ∧ a^2 ≤ (n : ℝ)^i) ∨ a ≤ (k : ℝ)^i) :
    a * b^k * (n : ℝ)^(r-i) ≤ max ((k : ℝ)^r) ((n : ℝ)^r / s^k) := by sorry

end TraceOrdersChallenge
