module

public import DyadProfile.Testing

public section
open Finset Real
open Finset Real
open DyadProfile
open scoped Classical

namespace DyadProfileChallenge

theorem divergence {S : Type} [Fintype S] (p q : S → ℝ)
    (hp : Law p) (hq : Law q) (hs : Covers p q) :
    gap p q ≤ kl p q := by
  exact DyadProfile.divergence p q hp hq hs

theorem pooling {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (w : I → ℝ) (p : I → S → ℝ) (c : I → J) (r q : J → S → ℝ)
    (hr : ∀ j a, ∑ i with c i = j, w i * p i a =
      ∑ i with c i = j, w i * r j a) :
    loss w p (q ∘ c) = loss w p (r ∘ c) + loss w (r ∘ c) (q ∘ c) := by
  exact DyadProfile.pooling w p c r q hr

theorem optimal {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (w : I → ℝ) (p : I → S → ℝ) (c : I → J) (r q : J → S → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ j a, ∑ i with c i = j, w i * p i a =
      ∑ i with c i = j, w i * r j a)
    (hl : ∀ j, Law (r j)) (hq : ∀ j, Law (q j)) (hs : ∀ j, Covers (r j) (q j)) :
    loss w p (r ∘ c) + ∑ i, w i * gap (r (c i)) (q (c i)) ≤ loss w p (q ∘ c) := by
  exact DyadProfile.optimal w p c r q hw hr hl hq hs

theorem triangle {S : Type} [Fintype S] (p q r : S → ℝ) :
    gap p q ≤ 2 * (gap p r + gap q r) := by
  exact DyadProfile.triangle p q r

theorem separated {I S : Type} [Fintype I] [Fintype S]
    (p q : I → I → S → ℝ) (i j : I)
    (he : ∀ t, t ≠ i → t ≠ j → q i t = q j t) :
    spread p i j ≤ 2 * (row p q i + row p q j) := by
  exact DyadProfile.separated p q i j he

theorem minority {I S C : Type} [Fintype I] [Fintype S]
    (p q : I → I → S → ℝ) (a : I → C) (B : Finset I) (s : ℝ) (e : ℕ)
    (hb : B.Nonempty) (hs : 0 ≤ s)
    (hm : ∀ c, e ≤ (B.filter fun i => a i ≠ c).card)
    (hd : ∀ i ∈ B, ∀ j ∈ B, a i ≠ a j → s ≤ spread p i j)
    (he : ∀ i ∈ B, ∀ j ∈ B, ∀ t, t ≠ i → t ≠ j → q i t = q j t) :
    e * s / 4 ≤ ∑ i ∈ B, row p q i := by
  exact DyadProfile.minority p q a B s e hb hs hm hd he

theorem collision {I S : Type} [Fintype I] [Fintype S]
    (w : I → ℝ) (f p q : I → S → ℝ) (i j : I) (b : ℝ)
    (hw : ∀ t, 0 ≤ w t) (hi : b ≤ w i) (hj : b ≤ w j)
    (hne : i ≠ j) (he : q i = q j)
    (hf : ∀ t, Law (f t)) (hp : ∀ t, Law (p t)) (hq : ∀ t, Law (q t))
    (hfp : ∀ t, Covers (f t) (p t)) (hfq : ∀ t, Covers (f t) (q t)) :
    b * gap (p i) (p j) ≤ 4 * (loss w f p + loss w f q) := by
  exact DyadProfile.collision w f p q i j b hw hi hj hne he hf hp hq hfp hfq

theorem affinity {S : Type} [Fintype S] (p q : S → ℝ) (hp : Law p) (hq : Law q) :
    ∑ a, √(p a) * √(q a) = 1 - gap p q / 2 := by
  exact DyadProfile.affinity p q hp hq

theorem competition {I S : Type} [Fintype I] [Fintype S]
    (p q : I → S → ℝ) (t : ℝ)
    (hp : ∀ i, Law (p i)) (hq : ∀ i, Law (q i)) :
    (∑ x : I → S with mass p x * exp (2*t) ≤ mass q x, mass p x) ≤
      exp (-t - (∑ i, gap (p i) (q i)) / 2) := by
  exact DyadProfile.competition p q t hp hq

theorem family {I S M : Type} [Fintype I] [Fintype S]
    (p : I → S → ℝ) (q : M → I → S → ℝ) (A : Finset M) (t d : ℝ)
    (hp : ∀ i, Law (p i)) (hq : ∀ m ∈ A, ∀ i, Law (q m i))
    (hd : ∀ m ∈ A, d ≤ ∑ i, gap (p i) (q m i)) :
    (∑ x : I → S with ∃ m ∈ A, mass p x * exp (2*t) ≤ mass (q m) x, mass p x) ≤
      A.card * exp (-t - d / 2) := by
  exact DyadProfile.family p q A t d hp hq hd

end DyadProfileChallenge
