module

public import TraceOrders.Main

public section
open Finset Filter Topology
open scoped Classical
open TraceOrders

namespace TraceOrdersChallenge

theorem freeSegments (q β H : ℝ) (k e : ℕ) (he : 2*e ≤ k)
    (hq : 0 ≤ q) (hb : 0 ≤ β) (hB : β ≤ H) (hQ : q ≤ H^2) :
    q^e * β^(k-2*e) ≤ H^k := by
  exact TraceOrders.freeSegments q β H k e he hq hb hB hQ

theorem loopRates (x : ℝ) (hx : 2 < x) (h : x^3 - x^2 - x - 3 = 0) :
    21/10 < x ∧ x < 11/5 ∧ 3^4 < x^6 ∧ x^4 < 3^3 := by
  exact TraceOrders.loopRates x hx h

theorem tailSum (q s : ℝ) (hs : 0 < s) (hq : q < s^2) (n : ℕ) :
    1 + ∑ j ∈ range n, (q-1) / s^2 * (q / s^2)^j =
      (s^2 - 1 - (q-1) * (q / s^2)^n) / (s^2 - q) := by
  exact TraceOrders.tailSum q s hs hq n

theorem separation (r : ℕ) (I : Finset ℕ) (i : ℕ)
    (hi : i ∈ I) (hr : ∀ j ∈ I, j ≤ r) (X : ℕ → ℕ → ℝ)
    (hX : ∀ a : ℕ, 0 < a → Tendsto
        (fun t => ∑ j ∈ I, X j t * (a : ℝ)^(r-j)) atTop (𝓝 0)) :
    Tendsto (X i) atTop (𝓝 0) := by
  exact TraceOrders.separation r I i hi hr X hX

theorem sampling (r q i : ℕ) (s C z : ℝ) (h : ℕ)
    (T A : ℕ → ℕ → ℝ) (P : ℕ → Polynomial ℝ)
    (hi : i < r) (hq : 1 < q) (hs : s^2 = (q : ℝ))
    (hz : 0 < z) (hz' : z < 1) (hT : Taylor r T A C h) (hP : Fits r s T P) :
    Tendsto (fun t : ℕ => (A i (lengthAt r t) - values P i (lengthAt r t)) *
      ((q : ℝ)^(r-i) * z)^t) atTop (𝓝 0) := by
  exact TraceOrders.sampling r q i s C z h T A P hi hq hs hz hz' hT hP

theorem necessary (r q i : ℕ) (s C w b : ℝ) (h : ℕ)
    (T A : ℕ → ℕ → ℝ) (P : ℕ → Polynomial ℝ)
    (hi : i < r) (hq : 1 < q) (hs : s^2 = (q : ℝ))
    (hT : Taylor r T A C h) (hP : Fits r s T P)
    (hA : Tendsto (A i) atTop (𝓝 w)) (hd : Detects q (A i) w b) :
    P i = Polynomial.C w ∧ b^(2*r) * (q : ℝ)^(r-i) ≤ 1 := by
  exact TraceOrders.necessary r q i s C w b h T A P hi hq hs hT hP hA hd

theorem absorption (r q i n k : ℕ) (b s : ℝ) (hr : 0 < r) (hi : i ≤ r)
    (hb : 0 ≤ b) (hs : 0 < s) (hq : s^2 = (q : ℝ))
    (h : b^(2*r) * (q : ℝ)^(r-i) ≤ 1) :
    b^k * (n : ℝ)^(r-i) ≤ max 1 ((n : ℝ)^r / s^k) := by
  exact TraceOrders.absorption r q i n k b s hr hi hb hs hq h

theorem sufficient (r q : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (P : ℕ → Polynomial ℝ) (b : ℕ → ℝ)
    (hr : 0 < r) (hs : 0 < s) (hq : s^2 = (q : ℝ))
    (hc : 0 ≤ C) (hT : Taylor r T A C h)
    (hb : ∀ i < r, 0 ≤ b i)
    (hRate : ∀ i < r, ∀ k : ℕ, 0 < k →
      |A i k - values P i k| ≤ C * (k : ℝ)^h * b i ^ k)
    (hTest : ∀ i < r, b i ^ (2*r) * (q : ℝ)^(r-i) ≤ 1) :
    Fits r s T P := by
  exact TraceOrders.sufficient r q s C h T A P b hr hs hq hc hT hb hRate hTest

theorem sharp (r q : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (P : ℕ → Polynomial ℝ) (w b : ℕ → ℝ)
    (hr : 0 < r) (hq : 1 < q) (hs : 0 < s) (he : s^2 = (q : ℝ))
    (hc : 0 ≤ C) (hT : Taylor r T A C h)
    (hb : ∀ i < r, 0 ≤ b i) (hdecay : ∀ i < r, b i < 1)
    (hRate : ∀ i < r, ∀ k : ℕ, 0 < k →
      |A i k - w i| ≤ C * (k : ℝ)^h * b i ^ k)
    (hDetect : ∀ i < r, Detects q (A i) (w i) (b i)) :
    Fits r s T P ↔ ∀ i < r, P i = Polynomial.C (w i) ∧
      b i ^ (2*r) * (q : ℝ)^(r-i) ≤ 1 := by
  exact TraceOrders.sharp r q s C h T A P w b hr hq hs he hc hT hb hdecay hRate hDetect

theorem criterion (q r i : ℕ) (x : ℝ) (hq : 0 < q) (hi : i ≤ r) :
    (x / (q : ℝ))^(2*r) * (q : ℝ)^(r-i) ≤ 1 ↔ x^(2*r) ≤ (q : ℝ)^(r+i) := by
  exact TraceOrders.criterion q r i x hq hi

theorem uniformBound (r q i n k : ℕ) (a b s : ℝ) (hr : 0 < r) (hi : i ≤ r)
    (hk : 0 < k) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) (hq : s^2 = (q : ℝ))
    (h : b^(2*r) * (q : ℝ)^(r-i) ≤ 1)
    (hc : (b^(4*r) * (q : ℝ)^(2*r-i) ≤ 1 ∧ a^2 ≤ (n : ℝ)^i) ∨ a ≤ (k : ℝ)^i) :
    a * b^k * (n : ℝ)^(r-i) ≤ max ((k : ℝ)^r) ((n : ℝ)^r / s^k) := by
  exact TraceOrders.uniformBound r q i n k a b s hr hi hk ha hb hs hq h hc

end TraceOrdersChallenge
