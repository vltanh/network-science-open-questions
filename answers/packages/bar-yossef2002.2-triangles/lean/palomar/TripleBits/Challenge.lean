module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical BigOperators
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TripleBits

abbrev Signs (I : Type) := I → Bool
abbrev Block (I : Type) := I → Signs I
abbrev Query (I : Type) := Signs I × Signs I
abbrev Table (B I : Type) := B → Block I

def sign (b : Bool) : ℝ := if b then -1 else 1

def entry (b y z : Bool) : ℕ := if b = (y ^^ z) then 1 else 0

def gap (x y : Bool) : ℕ := if x = y then 0 else 1

variable {I B : Type}

def delta (X Y : Block I) (i j : I) : ℝ := (sign (X i j) - sign (Y i j)) / 2

def linear (a : I → ℝ) (s : Finset I) (y : Signs I) := ∑ i ∈ s, a i * sign (y i)

variable [Fintype I]

def form (a : I → I → ℝ) (q : Query I) : ℝ :=
  linear (fun i => linear (a i) univ q.2) univ q.1

def normSq (a : I → I → ℝ) : ℝ := ∑ i, ∑ j, (a i j)^2

def hits (X : Block I) (q : Query I) : ℕ :=
  ∑ i, ∑ j, entry (X i j) (q.1 i) (q.2 j)

def dist (X Y : Block I) : ℕ :=
  ∑ i, ∑ j, gap (X i j) (Y i j)

def miss (X : Block I) (f : Query I → ℝ) (q : Query I) : ℝ :=
  if |(hits X q : ℝ) - f q| ≤ Fintype.card I / (64:ℝ) then 0 else 1

def risk (X : Block I) (f : Query I → ℝ) : ℝ := 𝔼 q, miss X f q

variable [Fintype B]

def loss (X : Table B I) (f : B → Query I → ℝ) : ℝ := 𝔼 b, risk (X b) (f b)

def ham (X Y : Table B I) : ℕ := ∑ b, dist (X b) (Y b)

def volume (B I : Type) [Fintype B] [Fintype I] : ℕ :=
  Fintype.card B * Fintype.card I^2

def ballWeight (X Y : Table B I) : ℝ :=
  (5/4 : ℝ)^(volume B I) * (64/125 : ℝ)^(ham X Y)

end TripleBits
-- END SHARED DEFINITIONS

open TripleBits
open scoped Classical BigOperators

namespace TripleBitsChallenge

theorem incidence {I : Type} [Fintype I] (X : Block I) (q : Query I) :
    (∑ i, ∑ j, ∑ b : Bool, ∑ c : Bool,
      if b = q.1 i ∧ c = q.2 j ∧ X i j = (b ^^ c) then 1 else 0) = hits X q ∧
    hits X q ≤ Fintype.card I ^ 2 := by sorry

theorem ratio (t₁ t₂ t₃ n s p g w : ℕ) (hw : w ≤ p) (hg : p = g * w)
    (pad : n ≤ 16*s*p)
    (edges : t₁ + 2*t₂ + 3*t₃ ≤ n * (s^2 * (2*p^2+w^2+4*w*p)))
    (tri : s^3*p*w^2 ≤ t₃) :
    t₁ + t₂ + t₃ ≤ 112*g^2*t₃ := by sorry

theorem normalize (w h : ℕ) (hw : 0 < w) (hh : h ≤ w^2) (a ε : ℝ)
    (small : ε ≤ 1/4 ∧ (w = 1 ∨ 128 * ε * w ≤ 1))
    (acc : |a - ((w:ℝ)^2 + h)| ≤ ε * ((w:ℝ)^2 + h)) :
    let d : ℝ := if w = 1 then (if a < 3/2 then 0 else 1) else a - (w:ℝ)^2
    |(h:ℝ) - d| ≤ w / (64:ℝ) := by sorry

theorem linearMoments {I : Type} [Fintype I] (a : I → ℝ) (s : Finset I) :
    (𝔼 y, (linear a s y)^2) = ∑ i ∈ s, (a i)^2 ∧
    (𝔼 y, (linear a s y)^4) ≤ 3 * (∑ i ∈ s, (a i)^2)^2 := by sorry

theorem moments {I : Type} [Fintype I] (a : I → I → ℝ) :
    (𝔼 q, (form a q)^2) = normSq a ∧ (𝔼 q, (form a q)^4) ≤ 9 * (normSq a)^2 := by sorry

theorem identity {I : Type} [Fintype I] (X Y : Block I) (q : Query I) :
    form (delta X Y) q = (hits X q : ℝ) - hits Y q ∧
    normSq (delta X Y) = dist X Y := by sorry

theorem smallBall {Q : Type} [Fintype Q] [Nonempty Q] (z f : Q → ℝ) (h : ℝ)
    (hp : 0 < h) (m2 : (𝔼 q, z q ^ 2) = h) (m4 : (𝔼 q, z q ^ 4) ≤ 9*h^2)
    (pos : ∀ q, 0 ≤ f q) (bad : ∀ q, h/64 < z q ^ 2 → 1 ≤ f q) :
    1/10 ≤ 𝔼 q, f q := by sorry

theorem block {I : Type} [Fintype I] [Nonempty I] (X Y : Block I) (f : Query I → ℝ) :
    (dist X Y : ℝ) ≤ (Fintype.card I : ℝ)^2 * (1/16 + 10 * (risk X f + risk Y f)) := by sorry

theorem representative {B I M : Type} [Fintype B] [Fintype I] [Nonempty I]
    (send : Table B I → M) (read : M → B → Query I → ℝ)
    (good : (𝔼 X, loss X (read (send X))) ≤ 1/100) :
    ∃ center : M → Table B I,
      (𝔼 X, (ham X (center (send X)) : ℝ)) ≤ 21/80 * volume B I := by sorry

theorem weight {B I : Type} [Fintype B] [Fintype I] (Y : Table B I) :
    (𝔼 X, ballWeight X Y) = (189/200 : ℝ) ^ volume B I := by sorry

theorem states {B I M : Type} [Fintype B] [Fintype I] [Fintype M]
    [Nonempty B] [Nonempty I] (send : Table B I → M) (read : M → B → Query I → ℝ)
    (good : (𝔼 X, loss X (read (send X))) ≤ 1/100) :
    (17/80 : ℝ) ≤ Fintype.card M * (189/200 : ℝ) ^ volume B I := by sorry

end TripleBitsChallenge
