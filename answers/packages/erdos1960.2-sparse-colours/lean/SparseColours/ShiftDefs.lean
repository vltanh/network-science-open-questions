module

public import SparseColours.ArticleDefs

/-! A random translation of the whole observation interval by independent fair coins. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours

/-- Number of heads in a string of coin flips. -/
def heads {b : ℕ} (σ : Fin b → Bool) : ℕ :=
  (univ.filter fun i => σ i = true).card

/-- Expectation against the law of the number of heads in b independent fair flips. -/
def fairMean (b : ℕ) (f : ℕ → ℝ) : ℝ :=
  avg fun σ : Fin b → Bool => f (heads σ)

/-- A bounded response to an independent binomial shift, up to uniform additive error. -/
def BinApprox (t L b : ℕ) (ε : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ g : ℕ → ℝ, (∀ i, |g i| ≤ 1) ∧ ∀ i, t ≤ i → i ≤ L →
    |f i - fairMean b (fun j => g (i-t+j))| ≤ ε

/-- Prefix multiset of the word, constant after the end of the word. -/
def prefixBag {V : Type} [Fintype V] {M : ℕ} (ω : Fresh V M) (m : ℕ) :
    Multiset (Pair V) := ↑((List.ofFn ω.val).take m)

/-- Observations outside the interval are set to the value at the empty graph. -/
def onBand {V A : Type} [Fintype V] (t L : ℕ) (F : Multiset (Pair V) → A)
    (x : ℕ → Multiset (Pair V)) (m : ℕ) : A :=
  if t ≤ m ∧ m ≤ L then F (x m) else F 0

/-- A common translation for the laws of all statistics invariant under leaf insertion.
The bound is tested against every bounded function of the entire observed path. -/
def PathShift (n t L b : ℕ) (ε : ℝ) : Prop :=
  ∃ Y : Fresh (Fin n) (L+t) → (Fin t → Bool) → ℕ → Multiset (Pair (Fin n)),
    (∀ ω σ, Monotone (Y ω σ)) ∧
    ∀ {A : Type} (F : Multiset (Pair (Fin n)) → A), ignoresLeaves F →
    ∀ φ : (ℕ → A) → ℝ, (∀ p, |φ p| ≤ 1) →
    |avg (fun ω : Fresh (Fin n) (L+t) => φ (onBand t L F (prefixBag ω))) -
      avg (fun ω => avg (fun σ => fairMean b fun j =>
        φ (onBand t L F (fun m => Y ω σ (m-t+j)))))| ≤ ε

/-- Smoothing throughout a positive linear interval, uniformly in its starting point. -/
def BinomialShift : Prop :=
  ∀ D Γ : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ t : ℕ, n ≤ D*t → t ≤ Γ*n →
    ∃ b : ℕ, c*n ≤ b ∧ b ≤ t ∧ PathShift n t (Γ*n) b (Real.exp (-c*n))

end SparseColours
