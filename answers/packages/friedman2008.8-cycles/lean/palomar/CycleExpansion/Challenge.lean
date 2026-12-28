module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Cycle indicators in selective traces

The finite truncation estimate uses a factorial bound on the number of
occurrences. Further results support the exponential factor, subdivision
estimates and extraction of the principal polynomial. Their application
to random walks and marked graph patterns is a manuscript argument.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CycleExpansion

/-- No two different members of t conflict. -/
def separated {I : Type} (B : I → Finset I) (t : Finset I) :=
  ∀ i ∈ t, ∀ j ∈ t, i ≠ j → j ∉ B i

/-- Terms of degree strictly below the cutoff in the occurrence expansion. -/
def partialMarks {I : Type} (s : Finset I) (z : I → ℂ) (L : ℕ) : ℂ :=
  ∑ t ∈ s.powerset with t.card < L, ∏ i ∈ t, (z i - 1)

/-- Factorial upper bounds for the tail of the occurrence count. -/
def packingTail {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (N : Ω → ℕ) (D : ℕ) (C : ℝ) :=
  ∀ j : ℕ, (∑ ω, if D*j ≤ N ω then p ω else 0) ≤ C^j / (j.factorial : ℝ)

/-- Difference at the leading exponential rate. -/
def step (q : ℝ) (f : ℕ → ℝ) (k : ℕ) := f (k+1) - q * f k

/-- Polynomial loss of degree b at rate s. -/
def small (s : ℝ) (b : ℕ) (f : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |f k| ≤ C*(k+1:ℝ)^b*s^k

/-- Polynomial in the binomial basis. -/
def newton (c : ℕ → ℝ) (p k : ℕ) := ∑ i ∈ range p, c i * k.choose i

end CycleExpansion

open CycleExpansion

namespace CycleExpansionChallenge

theorem cover {I E : Type} (s : Finset I) (t : Finset E) (U : E → Finset I)
    (D : ℕ) (hb : ∀ e ∈ t, (U e).card ≤ D)
    (h : ∀ i ∈ s, ∃ e ∈ t, i ∈ U e) : s.card ≤ D*t.card := by sorry

theorem packing {I : Type} (s : Finset I) (B : I → Finset I)
    (D : ℕ) (hb : ∀ i ∈ s, (B i).card ≤ D)
    (hi : ∀ i, i ∈ B i) (hs : ∀ i j, i ∈ B j → j ∈ B i) :
    ∃ t ⊆ s, separated B t ∧ s.card ≤ D*t.card := by sorry

theorem arrows {I : Type} (s : Finset I) (l : I → ℕ) (n : ℕ) :
    n.descFactorial (∑ i ∈ s, l i) ≤ ∏ i ∈ s, n.descFactorial (l i) := by sorry

theorem exponential {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (N : Ω → ℕ)
    (D : ℕ) (C x : ℝ) (hp : ∀ ω, 0 ≤ p ω) (hd : 0 < D)
    (hc : 0 ≤ C) (hx : 1 ≤ x) (ht : packingTail p N D C) :
    (∑ ω, p ω * x^(N ω)) ≤ x^D * Real.exp (C*x^D) := by sorry

theorem omitted {I : Type} (s : Finset I) (z : I → ℂ) (L : ℕ) (x : ℝ)
    (hx : 1 ≤ x) (hz : ∀ i ∈ s, ‖z i - 1‖ ≤ x) :
    ‖(∏ i ∈ s, z i) - partialMarks s z L‖ ≤
      if L ≤ s.card then (2*x)^s.card else 0 := by sorry

theorem truncation {Ω I : Type} [Fintype Ω] (p : Ω → ℝ) (S : Ω → Finset I)
    (z : I → ℂ) (F : Ω → ℂ) (D L : ℕ) (C x A M : ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hd : 0 < D) (hc : 0 ≤ C)
    (hx : 1 ≤ x) (ha : 1 ≤ A) (hm : 0 ≤ M)
    (ht : packingTail p (fun ω => (S ω).card) D C)
    (hz : ∀ i, ‖z i - 1‖ ≤ x) (hf : ∀ ω, ‖F ω‖ ≤ M) :
    A^L * ‖∑ ω, (p ω : ℂ) * F ω *
        ((∏ i ∈ S ω, z i) - partialMarks (S ω) z L)‖ ≤
      M * ((A*(2*x))^D * Real.exp (C*(A*(2*x))^D)) := by sorry

theorem rankBound (v e c a t : ℕ) (ho : e = v+a) (hc : c ≤ a+1)
    (ht : t+v = e+c) : t ≤ 2*a+1 := by sorry

theorem decorations {I E : Type} (s : Finset I) (t : Finset E) (U : E → Finset I)
    (D a : ℕ) (hb : ∀ e ∈ t, (U e).card ≤ D) (ht : t.card ≤ 2*a+1)
    (h : ∀ i ∈ s, ∃ e ∈ t, i ∈ U e) : s.card ≤ D*(2*a+1) := by sorry

theorem poisson (w : ℂ) (b : ℕ) :
    HasSum (fun j : ℕ => (j.descFactorial b:ℂ)*w^j/(j.factorial:ℂ))
      (w^b * Complex.exp w) := by sorry

theorem gap {I : Type} [Finite I] (f : (I → ℕ) → ℝ) (s : ℝ) (h : Antitone f) :
    ∃ t < s, ∀ l, f l < s → f l ≤ t := by sorry

theorem windows (F : ℕ → ℝ) (a C : ℝ) (s : ℕ) (hs : 0 < s) (ha : 0 ≤ a)
    (hi : ∀ k < s, F k ≤ C*a^k)
    (ht : ∀ k, F (s+k) ≤ a^s * F k) :
    ∀ k, F k ≤ C*a^k := by sorry

theorem repeats (s : ℝ) (a l : ℕ) (hs : 1 ≤ s) (ha : 2 ≤ a) :
    (s^2)^l ≤ s^(a*l) := by sorry

theorem firstOrder (q s : ℝ) (b : ℕ) (f : ℕ → ℝ)
    (hs : 0 < s) (hq : s < q) (hf : small s b (step q f)) :
    ∃ c : ℝ, small s b (fun k => f k - q^k*c) := by sorry

theorem primitive (c : ℕ → ℝ) (q u : ℝ) (p k : ℕ) :
    newton (fun i => if i = 0 then u else c (i-1)/q) (p+1) (k+1) -
      newton (fun i => if i = 0 then u else c (i-1)/q) (p+1) k = newton c p k / q := by sorry

theorem principal (q s : ℝ) (b p : ℕ) (f : ℕ → ℝ)
    (hs : 0 < s) (hq : s < q) (hf : small s b ((step q)^[p] f)) :
    ∃ c : ℕ → ℝ, small s b (fun k => f k - q^k*newton c p k) := by sorry

end CycleExpansionChallenge
