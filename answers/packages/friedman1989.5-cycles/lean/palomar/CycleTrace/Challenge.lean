module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-!
# Traces of independent cycles

These statements include the integer sampling test, the finite
threshold calculation and supporting analytic and spectral estimates.
The criterion takes Taylor, growth and detection estimates as hypotheses.
-/

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CycleTrace

/-- The trace minus its leading term, scaled by the size to the requested order. -/
def Expansion (r q : ℕ) (T A : ℕ → ℕ → ℝ) (C : ℝ) (h : ℕ) : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k →
    |T n k - ∑ i ∈ range r, A i k * (n : ℝ)^(r-i)| ≤ C * (k : ℝ)^h * (q : ℝ)^k

/-- The combined error when the polynomial part at each positive order vanishes. -/
def Fits (r q : ℕ) (s : ℝ) (T : ℕ → ℕ → ℝ) : Prop :=
  ∃ (C : ℝ) (h : ℕ), 0 ≤ C ∧ ∀ n k : ℕ, 0 < n → 0 < k →
    |T n k| ≤ C * (k : ℝ)^h * ((q : ℝ)^k + (n : ℝ)^r * s^k)

/-- The maximum growth observed through each index detects the indicated radii. -/
def Detects (r q : ℕ) (A : ℕ → ℕ → ℝ) (μ : ℕ → ℝ) : Prop :=
  ∀ i < r, ∀ x : ℝ, (q : ℝ)^r ≤ x →
    (∃ (C : ℝ) (h : ℕ), 0 ≤ C ∧ ∀ j ≤ i, ∀ k : ℕ, 0 < k →
       |A j k|^(2*r) ≤ C * (k : ℝ)^h * x^k) → μ i ^ (2*r) ≤ x

/-- Test on the cumulative nonbacktracking radii of feasible graphs. -/
def Test (r q : ℕ) (μ : ℕ → ℝ) : Prop :=
  ∀ i < r, μ i ^ (2*r) ≤ (q : ℝ)^(r+i)

end CycleTrace

open CycleTrace

namespace CycleTraceChallenge

theorem comparison {E : Type} [Fintype E] [Nonempty E] (N : E → Finset E)
    (f w : E → ℝ) (a b : ℝ) (hf : ∀ e, 0 < f e) (hw : ∀ e, 0 < w e)
    (he : ∀ e, ∑ j ∈ N e, f j = a * f e)
    (hu : ∀ e, ∑ j ∈ N e, w j ≤ b * w e) : a ≤ b := by sorry

theorem degreeBound {E : Type} [Fintype E] [Nonempty E] (N : E → Finset E)
    (f : E → ℝ) (a : ℝ) (i : ℕ) (hf : ∀ e, 0 < f e)
    (he : ∀ e, ∑ j ∈ N e, f j = a * f e)
    (hp : ∀ e, 0 < (N e).card)
    (hs : ∀ e, ∀ j ∈ N e, (N e).card + (N j).card ≤ 2*i+2) :
    a ≤ (i : ℝ)+1 := by sorry

theorem powerTail (q u B : ℝ) (h b : ℕ) (f : ℕ → ℝ) (hu : 0 < u)
    (hq : u < q) (hb : 0 ≤ B)
    (hf : ∀ l : ℕ, |f l| ≤ B * (l+1 : ℝ)^h * u^l) :
    Summable (fun l : ℕ => f l / q^l) ∧
      ∃ C : ℝ, ∀ k : ℕ, ∀ p : ℕ → ℝ, (∀ l : ℕ, |p l| ≤ (l+1 : ℝ)^b) →
        Summable (fun l : ℕ => f (k+l) * p l / q^l) ∧
        |∑' l : ℕ, f (k+l) * p l / q^l| ≤ C * (k+1 : ℝ)^h * u^k := by sorry

theorem radial (q t : ℝ) (hq : 0 < q) (ht : 0 < t) (hle : t ≤ q)
    (F : ℕ → ℕ → ℝ) (h0 : ∀ j, F 0 j = (t/q)^j)
    (hz : ∀ l, F (l+1) 0 = (q+1) * F l 1)
    (hs : ∀ l j, F (l+1) (j+1) = F l j + q * F l (j+2)) :
    ∀ l j, F l j ≤ (t+q/t)^l * (t/q)^j := by sorry

theorem mesh (N : ℕ) (L M : ℝ) (f : ℝ → ℝ) (hN : 0 < N) (hL : 0 ≤ L)
    (hc : 2*L ≤ (N : ℝ)^2) (h0 : |f 0| ≤ 1)
    (hg : ∀ n ≥ N, |f (1/(n:ℝ))| ≤ 1)
    (hl : ∀ x ∈ Set.Icc 0 (1/(N:ℝ)), ∀ y ∈ Set.Icc 0 (1/(N:ℝ)),
      |f x - f y| ≤ L * M * |x-y|)
    (hm : ∃ x ∈ Set.Icc 0 (1/(N:ℝ)), M = |f x|) : M ≤ 2 := by sorry

theorem projection {V E : Type} (star : V → Finset E) (head : E → V)
    (rev : E → E) (f : E → ℝ) (F : V → ℝ) (t : ℝ) (v : V) (ht : 1 < t)
    (hi : ∀ e, rev (rev e) = e) (hv : ∀ e ∈ star v, head (rev e) = v)
    (hs : ∑ e ∈ star v, f e = F v)
    (he : ∀ e, t * f e = F (head e) - f (rev e)) :
    ∑ e ∈ star v, F (head e) = (t + ((star v).card - (1:ℝ))/t) * F v := by sorry

theorem push {I : Type} (s : Finset I) (u v : I → ℝ) (a b : ℝ)
    (hx : ∑ i ∈ s, (u i)^2 ≤ a) (hy : ∑ i ∈ s, (v i)^2 ≤ b) :
    ∑ i ∈ s, u i * v i ≤ Real.sqrt a * Real.sqrt b := by sorry

theorem geometric (a b n v : ℝ) (i k : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 0 < n) (h1 : n * a^k ≤ v) (h2 : b^k ≤ n^i * v) :
    (a^i * b)^k ≤ v^(i+1) := by sorry

theorem balance (a b w : ℝ) (i k : ℕ) (ha : 0 < a) (hb : 0 ≤ b)
    (hw : 0 < w) (h : a^i * b ≤ w^(i+1)) :
    b^k ≤ ((w/a)^k)^i * w^k := by sorry

theorem isolate (r : ℕ) (I : Finset ℕ) (i : ℕ) (X : ℕ → ℝ) (B : ℝ)
    (hi : i ∈ I) (hr : ∀ j ∈ I, j ≤ r) (hB : 0 ≤ B)
    (hx : ∀ a : ℕ, 0 < a → a ≤ 2^I.card →
      |∑ j ∈ I, X j * (a : ℝ)^(r-j)| ≤ B) :
    |X i| ≤ (1+2^r : ℝ)^I.card * B := by sorry

theorem integerSample (r q k : ℕ) (s : ℝ) (hr : 0 < r) (hq : 0 < q)
    (hs : 0 < s) (he : s^2 = (q : ℝ)) :
    ∃ m : ℕ, 0 < m ∧ (q : ℝ)^k ≤ (m : ℝ)^(2*r) ∧
      (m : ℝ)^r * s^k ≤ 2^r * (q : ℝ)^k := by sorry

theorem sampling (r q : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (hr : 0 < r) (hq : 0 < q) (hs : 0 < s) (he : s^2 = (q : ℝ)) (hc : 0 ≤ C)
    (hT : Expansion r q T A C h) (hF : Fits r q s T) :
    ∃ (B : ℝ) (H : ℕ), 0 ≤ B ∧ ∀ i < r, ∀ k : ℕ, 0 < k →
      |A i k|^(2*r) ≤ B * (k : ℝ)^H * ((q : ℝ)^(r+i))^k := by sorry

theorem absorb (r q i n k : ℕ) (b s : ℝ) (hr : 0 < r) (hi : i ≤ r)
    (hb : 0 ≤ b) (hs : 0 < s) (hq : s^2 = (q : ℝ))
    (h : b^(2*r) ≤ (q : ℝ)^(r+i)) :
    b^k * (n : ℝ)^(r-i) ≤ (q : ℝ)^k + (n : ℝ)^r * s^k := by sorry

theorem criterion (r q : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (μ : ℕ → ℝ) (hr : 0 < r) (hq : 0 < q) (hs : 0 < s)
    (he : s^2 = (q : ℝ)) (hc : 0 ≤ C) (hT : Expansion r q T A C h)
    (hb : ∀ i < r, ∀ k : ℕ, 0 < k →
      |A i k| ≤ C * (k : ℝ)^h * (max s (μ i))^k)
    (hd : Detects r q A μ) :
    Fits r q s T ↔ Test r q μ := by sorry

theorem obstruction (d : ℕ) (hd : 93 ≤ d) :
    ∃ i : ℕ, i+2 ≤ d ∧ (2*d-1)^(d+1+i) < (i+1)^(2*(d+1)) := by sorry

theorem threshold (d : ℕ) (μ : ℕ → ℝ) (hd : 2 ≤ d)
    (hn : ∀ i, 0 ≤ μ i) (hu : ∀ i, μ i ≤ (i : ℝ)+1)
    (hl : ∀ i, i+2 ≤ d → (i : ℝ)+1 ≤ μ i)
    (h2 : d = 2 → μ 2 ^ 2 ≤ 6) :
    Test (d+1) (2*d-1) μ ↔ d ≤ 92 := by sorry

theorem cutoff (d : ℕ) (s C : ℝ) (h : ℕ) (T A : ℕ → ℕ → ℝ)
    (μ : ℕ → ℝ) (hd : 2 ≤ d) (hs : 0 < s) (he : s^2 = ((2*d-1 : ℕ) : ℝ))
    (hc : 0 ≤ C) (hT : Expansion (d+1) (2*d-1) T A C h)
    (hb : ∀ i < d+1, ∀ k : ℕ, 0 < k →
      |A i k| ≤ C * (k : ℝ)^h * (max s (μ i))^k)
    (hdet : Detects (d+1) (2*d-1) A μ)
    (hn : ∀ i, 0 ≤ μ i) (hu : ∀ i, μ i ≤ (i : ℝ)+1)
    (hl : ∀ i, i+2 ≤ d → (i : ℝ)+1 ≤ μ i)
    (h2 : d = 2 → μ 2 ^ 2 ≤ 6) :
    Fits (d+1) (2*d-1) s T ↔ d ≤ 92 := by sorry

end CycleTraceChallenge
