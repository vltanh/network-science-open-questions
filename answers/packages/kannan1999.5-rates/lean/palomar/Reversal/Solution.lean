module

public import Reversal.Signs

public section
open Finset
open Reversal
open scoped Classical BigOperators

namespace ReversalChallenge

theorem diagonal (a b c d : ℝ) :
    (a-c)^2+(b-d)^2+(a-b+c-d)^2 = (a-b)^2+(b-c)^2+(c-d)^2+(d-a)^2 := by
  exact Reversal.diagonal a b c d

theorem compareRates {X : Type} (A B : X → ℝ) (a b C D r W : ℝ)
    (cp : 0 < C) (dn : 0 ≤ D) (rn : 0 ≤ r)
    (base : bottom A a) (mixed : bottom (fun x => A x + r*B x) b)
    (forms : ∀ x, 0 ≤ B x ∧ B x ≤ W*A x)
    (parity : ∃ x, A x = 2*C ∧ B x = 0) :
    gap a (C+r*D) ≤ gap b (C+r*D) ∧
    gap b (C+r*D) ≤ gap (min ((1+r*W)*a) (2*C)) (C+r*D) ∧
    (gap a C < gap b (C+r*D) ↔
      ∀ x, r*(D*a-C*B x) < C*(A x-a)) := by
  exact Reversal.compareRates A B a b C D r W cp dn rn base mixed forms parity

theorem tangent (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    a*(Real.log u - Real.log v + 1) - (u/v)*b ≤ edge a b := by
  exact Reversal.tangent a b u v ha hb hu hv

theorem localStep {V I : Type} [Fintype I] [Nonempty I] (S : Frame V I)
    (f : V → ℝ) (hf : ∀ x, 0 < f x) (x : V) (i : I) :
    (2*Fintype.card I : ℝ) * around S (walk S f) x i ≤
    ∑ j, if j = i then 0 else
      around S f x i + around S f (S.go x j) (S.turn x j i) := by
  exact Reversal.localStep S f hf x i

theorem decay {V I : Type} [Fintype I] [Nonempty I] [Fintype V] (S : Frame V I)
    (f : V → ℝ) (hf : ∀ x, 0 < f x) :
    (Fintype.card I : ℝ) * cost S (walk S f) ≤
      (Fintype.card I - 1 : ℝ) * cost S f := by
  exact Reversal.decay S f hf

theorem dissipation {V I : Type} [Fintype I] [Nonempty I] [Fintype V] (S : Frame V I)
    (f : V → ℝ) (hf : ∀ x, 0 < f x) :
    2*(Fintype.card I : ℝ) * (raw f - raw (walk S f)) ≤ cost S f := by
  exact Reversal.dissipation S f hf

theorem budget {V I : Type} [Fintype I] [Nonempty I] [Fintype V] (S : Frame V I)
    (f : V → ℝ) (hf : ∀ x, 0 < f x) (t : ℕ) :
    2*(raw f - raw ((walk S)^[t] f)) ≤ cost S f - cost S ((walk S)^[t] f) := by
  exact Reversal.budget S f hf t

theorem moments {V I : Type} [Fintype I] [Fintype V] (p : V → V → ℝ)
    (h : I → V → ℝ) (B : ℝ) (rules : Flips p h B) (x : V)
    (start : ∀ i, h i x = 1) (t : ℕ) :
    let u := (Fintype.card I : ℝ) * (1 - 1/B)^t
    law (row p x t) ∧ moment (row p x t) (totalSign h) = u ∧
    moment (row p x t) (fun y => (totalSign h y-u)^2) ≤ Fintype.card I := by
  exact Reversal.moments p h B rules x start t

theorem obstruction {V I : Type} [Fintype I] [Fintype V] (p : V → V → ℝ)
    (h : I → V → ℝ) (B : ℝ) (rules : Flips p h B) (x : V)
    (start : ∀ i, h i x = 1) (t : ℕ) (q : V → ℝ) (hq : law q)
    (variance : moment q (fun y => (totalSign h y)^2) ≤ Fintype.card I) :
    ((Fintype.card I : ℝ) * (1 - 1/B)^t)^2 * (1 - variation (row p x t) q) ≤
      4 * Fintype.card I := by
  exact Reversal.obstruction p h B rules x start t q hq variance

end ReversalChallenge
