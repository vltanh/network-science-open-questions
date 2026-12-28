module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Order.Polynomial
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Principal coefficients of the selective trace

The results concern recovery from Taylor data, cancellation by length
averaging, bounds on single-use incidences, and the weights for a
cycle meeting a fixed graph. Translating a walk enumeration to these
hypotheses is part of the manuscript.
-/

@[expose] public section
open Finset Filter
open scoped Classical Topology
noncomputable section

namespace SelectiveCoefficients

/-- An absolute moment of the coefficients of a power series at a positive radius. -/
def majorant (a : ℕ → ℝ) (r M : ℝ) :=
  HasSum (fun j : ℕ => |a j| * r^j) M

/-- A coefficient of the Taylor series about one. -/
def moment (a : ℕ → ℝ) (h : ℕ) := ∑' j : ℕ, a j * (j.choose h : ℝ)

/-- An average of polynomial values on the integer interval from k to 2k. -/
def average (w : ℕ → ℕ → ℝ) (P : Polynomial ℝ) (k : ℕ) :=
  ∑ j ∈ range (k+1), w k j * P.eval ((k:ℝ)+j)

/-- Nonnegative normalized weights on the averaging interval. -/
def weights (w : ℕ → ℕ → ℝ) :=
  (∀ k j : ℕ, w k j ≥ 0) ∧ ∀ k : ℕ, ∑ j ∈ range (k+1), w k j = 1

/-- Expansion in x through the term with index p-1, averaged in length. -/
def expansion (w : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (P : ℕ → Polynomial ℝ)
    (p k : ℕ) :=
  ∑ j ∈ range p, average w (P j) k * (x k)^j

/-- Normalized contributions of an optional root tail. -/
def tails (q : ℝ) := 1 + ∑' j : ℕ, (q-1) * q⁻¹^(j+2)

/-- Normalized contributions of a positive connecting length per free dart. -/
def bridge (q : ℝ) := ∑' j : ℕ, q⁻¹^(j+2)

/-- Contribution per internal walk, before summing over endpoints. -/
def port (q a b c : ℝ) :=
  tails q * ((a*b-c)/(q*(q+1)) + c * bridge q * ((q-1)/(q+1)))

end SelectiveCoefficients

open SelectiveCoefficients

namespace SelectiveCoefficientsChallenge

theorem geometricBinomial (b η : ℝ) (hb : 1 ≤ b) (he : 0 < η)
    (N h j : ℕ) (hj : N ≤ j) :
    b^N * η^h * (j.choose h : ℝ) ≤ (b*(1+η))^j := by sorry

theorem certificate (a : ℕ → ℝ) (b η M : ℝ) (hb : 1 ≤ b) (he : 0 < η)
    (ha : majorant a (b*(1+η)) M) (N h : ℕ) :
    |moment a h - ∑ j ∈ range N, a j * (j.choose h : ℝ)| ≤ M / (b^N * η^h) := by sorry

theorem averageZero (w : ℕ → ℕ → ℝ) (P : Polynomial ℝ) (hw : weights w)
    (h : Tendsto (average w P) atTop (𝓝 0)) : P = 0 := by sorry

theorem cancellation (w : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (P : ℕ → Polynomial ℝ)
    (p : ℕ) (hw : weights w) (hx : ∀ k, 0 < x k)
    (hd : ∀ i < p, ∀ j : ℕ, 0 < j →
      Tendsto (fun k => average w (P i) k * (x k)^j) atTop (𝓝 0))
    (he : ∀ i < p, Tendsto (fun k => expansion w x P p k / (x k)^i) atTop (𝓝 0)) :
    ∀ i < p, P i = 0 := by sorry

theorem localIncidences (d m c : ℕ) (hm : m ≤ d) (hp : m = d → Even d)
    (hd : 3 ≤ d ∨ c = 1) (h0 : 1 ≤ d) : m + 4 ≤ 2*d + 2*c := by sorry

theorem singles {V : Type} (s : Finset V) (d m c : V → ℕ) (h a : ℕ)
    (h0 : ∀ v ∈ s, 1 ≤ d v) (hm : ∀ v ∈ s, m v ≤ d v)
    (hp : ∀ v ∈ s, m v = d v → Even (d v))
    (hd : ∀ v ∈ s, 3 ≤ d v ∨ c v = 1)
    (hc : ∑ v ∈ s, c v ≤ 2)
    (hg : (∑ v ∈ s, d v) + 2 = 2*h + 2*s.card)
    (ha : ∑ v ∈ s, m v = 2*a) : a ≤ 2*h := by sorry

theorem poleOrder (i r t τ h a m p : ℕ) (ht : τ ≤ t) (hr : t + h = r)
    (ha : a ≤ 2*h) (hm : m + 2*r ≤ 2*i) (hp : p ≤ a + m)
    (hs : 0 < p → 0 < a) :
    p + 2*τ ≤ 2*i ∧ (0 < p → τ < i) ∧
      (i = τ + 1 → 0 < p → r = i ∧ t = τ ∧ h = 1 ∧ m = 0 ∧ p ≤ 2) := by sorry

theorem attachments (q : ℝ) (hq : 1 < q) :
    bridge q = 1/(q*(q-1)) ∧ tails q = (q+1)/q := by sorry

theorem portProduct (q a b c : ℝ) (hq : 1 < q) :
    port q a b c = a*b/q^2 := by sorry

theorem loss {I : Type} (s : Finset I) (q : ℝ) (a b c w : I → ℝ) (hq : 1 < q)
    (hw : ∀ i ∈ s, 0 ≤ w i * (a i * b i))
    (hp : ∃ i ∈ s, 0 < w i * (a i * b i)) :
    (∑ i ∈ s, w i * port q (a i) (b i) (c i)) =
      (∑ i ∈ s, w i * (a i * b i)) / q^2 ∧
    0 < ∑ i ∈ s, w i * port q (a i) (b i) (c i) := by sorry

end SelectiveCoefficientsChallenge
