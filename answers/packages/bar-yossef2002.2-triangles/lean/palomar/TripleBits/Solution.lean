module

public import TripleBits.Count

public section
open Finset
open TripleBits
open scoped Classical BigOperators

namespace TripleBitsChallenge

theorem incidence {I : Type} [Fintype I] (X : Block I) (q : Query I) :
    (∑ i, ∑ j, ∑ b : Bool, ∑ c : Bool,
      if b = q.1 i ∧ c = q.2 j ∧ X i j = (b ^^ c) then 1 else 0) = hits X q ∧
    hits X q ≤ Fintype.card I ^ 2 := by
  exact TripleBits.incidence X q

theorem ratio (t₁ t₂ t₃ n s p g w : ℕ) (hw : w ≤ p) (hg : p = g * w)
    (pad : n ≤ 16*s*p)
    (edges : t₁ + 2*t₂ + 3*t₃ ≤ n * (s^2 * (2*p^2+w^2+4*w*p)))
    (tri : s^3*p*w^2 ≤ t₃) :
    t₁ + t₂ + t₃ ≤ 112*g^2*t₃ := by
  exact TripleBits.ratio t₁ t₂ t₃ n s p g w hw hg pad edges tri

theorem normalize (w h : ℕ) (hw : 0 < w) (hh : h ≤ w^2) (a ε : ℝ)
    (small : ε ≤ 1/4 ∧ (w = 1 ∨ 128 * ε * w ≤ 1))
    (acc : |a - ((w:ℝ)^2 + h)| ≤ ε * ((w:ℝ)^2 + h)) :
    let d : ℝ := if w = 1 then (if a < 3/2 then 0 else 1) else a - (w:ℝ)^2
    |(h:ℝ) - d| ≤ w / (64:ℝ) := by
  exact TripleBits.normalize w h hw hh a ε small acc

theorem linearMoments {I : Type} [Fintype I] (a : I → ℝ) (s : Finset I) :
    (𝔼 y, (linear a s y)^2) = ∑ i ∈ s, (a i)^2 ∧
    (𝔼 y, (linear a s y)^4) ≤ 3 * (∑ i ∈ s, (a i)^2)^2 := by
  exact TripleBits.linearMoments a s

theorem moments {I : Type} [Fintype I] (a : I → I → ℝ) :
    (𝔼 q, (form a q)^2) = normSq a ∧ (𝔼 q, (form a q)^4) ≤ 9 * (normSq a)^2 := by
  exact TripleBits.moments a

theorem identity {I : Type} [Fintype I] (X Y : Block I) (q : Query I) :
    form (delta X Y) q = (hits X q : ℝ) - hits Y q ∧
    normSq (delta X Y) = dist X Y := by
  exact TripleBits.identity X Y q

theorem smallBall {Q : Type} [Fintype Q] [Nonempty Q] (z f : Q → ℝ) (h : ℝ)
    (hp : 0 < h) (m2 : (𝔼 q, z q ^ 2) = h) (m4 : (𝔼 q, z q ^ 4) ≤ 9*h^2)
    (pos : ∀ q, 0 ≤ f q) (bad : ∀ q, h/64 < z q ^ 2 → 1 ≤ f q) :
    1/10 ≤ 𝔼 q, f q := by
  exact TripleBits.smallBall z f h hp m2 m4 pos bad

theorem block {I : Type} [Fintype I] [Nonempty I] (X Y : Block I) (f : Query I → ℝ) :
    (dist X Y : ℝ) ≤ (Fintype.card I : ℝ)^2 * (1/16 + 10 * (risk X f + risk Y f)) := by
  exact TripleBits.block X Y f

theorem representative {B I M : Type} [Fintype B] [Fintype I] [Nonempty I]
    (send : Table B I → M) (read : M → B → Query I → ℝ)
    (good : (𝔼 X, loss X (read (send X))) ≤ 1/100) :
    ∃ center : M → Table B I,
      (𝔼 X, (ham X (center (send X)) : ℝ)) ≤ 21/80 * volume B I := by
  exact TripleBits.representative send read good

theorem weight {B I : Type} [Fintype B] [Fintype I] (Y : Table B I) :
    (𝔼 X, ballWeight X Y) = (189/200 : ℝ) ^ volume B I := by
  exact TripleBits.weight Y

theorem states {B I M : Type} [Fintype B] [Fintype I] [Fintype M]
    [Nonempty B] [Nonempty I] (send : Table B I → M) (read : M → B → Query I → ℝ)
    (good : (𝔼 X, loss X (read (send X))) ≤ 1/100) :
    (17/80 : ℝ) ≤ Fintype.card M * (189/200 : ℝ) ^ volume B I := by
  exact TripleBits.states send read good

end TripleBitsChallenge
