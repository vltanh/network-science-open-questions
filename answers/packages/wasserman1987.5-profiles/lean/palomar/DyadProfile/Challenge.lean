module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace DyadProfile

variable {S I : Type} [Fintype S]

/-- Probability vectors on the states of an oriented dyad. -/
def Law (p : S → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- The second vector assigns mass to every state used by the first. -/
def Covers (p q : S → ℝ) : Prop := ∀ a, 0 < p a → 0 < q a

/-- Finite divergence, used as a score only on covered profiles. -/
def kl (p q : S → ℝ) : ℝ := ∑ a, p a * (log (p a) - log (q a))

/-- Squared distance of the square roots, without a factor of one half. -/
def gap (p q : S → ℝ) : ℝ := ∑ a, (√(p a) - √(q a))^2

/-- Weighted loss on a family of empirical profiles. -/
def loss [Fintype I] (w : I → ℝ) (p q : I → S → ℝ) : ℝ :=
  ∑ i, w i * kl (p i) (q i)

/-- Total squared distance on one actor row, with a common dummy diagonal. -/
def row [Fintype I] (p q : I → I → S → ℝ) (i : I) : ℝ :=
  ∑ t, gap (p i t) (q i t)

/-- Distinguish two actors by their laws against all other actors. -/
def spread [Fintype I] (p : I → I → S → ℝ) (i j : I) : ℝ :=
  ∑ t, if t = i ∨ t = j then 0 else gap (p i t) (p j t)

/-- Likelihood on independent observations, one orientation per unordered dyad. -/
def mass [Fintype I] (p : I → S → ℝ) (x : I → S) : ℝ := ∏ i, p i (x i)

end DyadProfile

open Finset Real
open DyadProfile
open scoped Classical

namespace DyadProfileChallenge

theorem divergence {S : Type} [Fintype S] (p q : S → ℝ)
    (hp : Law p) (hq : Law q) (hs : Covers p q) :
    gap p q ≤ kl p q := by sorry

theorem pooling {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (w : I → ℝ) (p : I → S → ℝ) (c : I → J) (r q : J → S → ℝ)
    (hr : ∀ j a, ∑ i with c i = j, w i * p i a =
      ∑ i with c i = j, w i * r j a) :
    loss w p (q ∘ c) = loss w p (r ∘ c) + loss w (r ∘ c) (q ∘ c) := by sorry

theorem optimal {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (w : I → ℝ) (p : I → S → ℝ) (c : I → J) (r q : J → S → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ j a, ∑ i with c i = j, w i * p i a =
      ∑ i with c i = j, w i * r j a)
    (hl : ∀ j, Law (r j)) (hq : ∀ j, Law (q j)) (hs : ∀ j, Covers (r j) (q j)) :
    loss w p (r ∘ c) + ∑ i, w i * gap (r (c i)) (q (c i)) ≤ loss w p (q ∘ c) := by sorry

theorem triangle {S : Type} [Fintype S] (p q r : S → ℝ) :
    gap p q ≤ 2 * (gap p r + gap q r) := by sorry

theorem separated {I S : Type} [Fintype I] [Fintype S]
    (p q : I → I → S → ℝ) (i j : I)
    (he : ∀ t, t ≠ i → t ≠ j → q i t = q j t) :
    spread p i j ≤ 2 * (row p q i + row p q j) := by sorry

theorem minority {I S C : Type} [Fintype I] [Fintype S]
    (p q : I → I → S → ℝ) (a : I → C) (B : Finset I) (s : ℝ) (e : ℕ)
    (hb : B.Nonempty) (hs : 0 ≤ s)
    (hm : ∀ c, e ≤ (B.filter fun i => a i ≠ c).card)
    (hd : ∀ i ∈ B, ∀ j ∈ B, a i ≠ a j → s ≤ spread p i j)
    (he : ∀ i ∈ B, ∀ j ∈ B, ∀ t, t ≠ i → t ≠ j → q i t = q j t) :
    e * s / 4 ≤ ∑ i ∈ B, row p q i := by sorry

theorem collision {I S : Type} [Fintype I] [Fintype S]
    (w : I → ℝ) (f p q : I → S → ℝ) (i j : I) (b : ℝ)
    (hw : ∀ t, 0 ≤ w t) (hi : b ≤ w i) (hj : b ≤ w j)
    (hne : i ≠ j) (he : q i = q j)
    (hf : ∀ t, Law (f t)) (hp : ∀ t, Law (p t)) (hq : ∀ t, Law (q t))
    (hfp : ∀ t, Covers (f t) (p t)) (hfq : ∀ t, Covers (f t) (q t)) :
    b * gap (p i) (p j) ≤ 4 * (loss w f p + loss w f q) := by sorry

theorem affinity {S : Type} [Fintype S] (p q : S → ℝ) (hp : Law p) (hq : Law q) :
    ∑ a, √(p a) * √(q a) = 1 - gap p q / 2 := by sorry

theorem competition {I S : Type} [Fintype I] [Fintype S]
    (p q : I → S → ℝ) (t : ℝ)
    (hp : ∀ i, Law (p i)) (hq : ∀ i, Law (q i)) :
    (∑ x : I → S with mass p x * exp (2*t) ≤ mass q x, mass p x) ≤
      exp (-t - (∑ i, gap (p i) (q i)) / 2) := by sorry

theorem family {I S M : Type} [Fintype I] [Fintype S]
    (p : I → S → ℝ) (q : M → I → S → ℝ) (A : Finset M) (t d : ℝ)
    (hp : ∀ i, Law (p i)) (hq : ∀ m ∈ A, ∀ i, Law (q m i))
    (hd : ∀ m ∈ A, d ≤ ∑ i, gap (p i) (q m i)) :
    (∑ x : I → S with ∃ m ∈ A, mass p x * exp (2*t) ≤ mass (q m) x, mass p x) ≤
      A.card * exp (-t - d / 2) := by sorry

end DyadProfileChallenge
