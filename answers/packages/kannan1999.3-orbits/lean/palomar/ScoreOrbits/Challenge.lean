module

public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace ScoreOrbits

abbrev Board (V : Type) := (V → ℝ) × (V → V → ℝ)

def bit (a : ℝ) : Prop := a = 0 ∨ a = 1

def layer {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ) (j : ℕ)
    (T : Board V) : Prop :=
  (∀ z, bit (T.1 z)) ∧ (∀ z w, bit (T.2 z w)) ∧
  (∀ z w, T.2 z w + T.2 w z = if z = w then 0 else 1) ∧
  (∀ z, (∑ w ∈ A, T.2 z w) + (∑ w ∈ B, T.2 z w) +
    (1 - T.1 z) + (if z ∈ A then 0 else 2) = s z) ∧
  (∑ x ∈ A, (1 - T.1 x)) = j ∧ (∑ y ∈ B, T.1 y) = j

def forward {V : Type} (T : Board V) (x y : V) : Prop :=
  T.1 x = 1 ∧ T.1 y = 0 ∧ T.2 x y = 1

def back {V : Type} (T : Board V) (x y : V) : Prop :=
  T.1 x = 0 ∧ T.1 y = 1

def unitAt {V : Type} [DecidableEq V] (x z : V) : ℝ :=
  if z = x then 1 else 0

def turn {V : Type} [DecidableEq V] (x y : V) (T : Board V) : Board V :=
  (fun z => T.1 z - unitAt x z + unitAt y z,
   fun z w => T.2 z w - unitAt x z * unitAt y w + unitAt y z * unitAt x w)

def room {V : Type} (A B : Finset V) (s : V → ℝ) (n : ℝ) : Prop :=
  256 ≤ n ∧ n ≤ 3 * A.card ∧ 16 * (A.card : ℝ) ≤ 9 * n ∧
    (B.card : ℝ) ≤ n ∧ ∀ x ∈ A, 7 * n - 8 ≤ 16 * s x

def distance {I : Type} [Fintype I] (u v : I → ℝ) :=
  ∑ i, max (u i - v i) 0

def ticket (h c t m b : ℕ) : ℝ :=
  (1 - 1/(2:ℝ)^h) * (1/2)^(h*t) * (1/2)^(c*t) * (1/2)^(m - (h+c)*t - b) * (1/2)^b

end ScoreOrbits
-- END SHARED DEFINITIONS

open ScoreOrbits
open scoped Classical

namespace ScoreOrbitsChallenge

theorem differences {I : Type} [Fintype I] (a : I → ℝ) (n w g : ℝ)
    (hn : (Fintype.card I : ℝ) = n) (ha : ∑ i, a i = 0)
    (hw : ∑ i, (a i)^2 = w) (hg : ∑ i, (a i)^4 = g) :
    (∑ i, ∑ j, (a i - a j)^2) = 2*n*w ∧
    (∑ i, ∑ j, (a i - a j)^4) = 2*n*g + 6*w^2 := by sorry

theorem jumps {I : Type} [Fintype I] [DecidableEq I] (a : I → ℝ) (n m N w : ℝ)
    (hn : (Fintype.card I : ℝ) = n) (hN : n*m = N)
    (ha : ∑ i, a i = 0) (hw : ∑ i, (a i)^2 = w) :
    let p := fun i j => (m+a i)*(m-a j)
    let d := fun i j => if i = j then 0 else 8-4*(a i-a j)
    (∑ i, ∑ j, p i j * d i j) = 8*(N^2 - n*m^2 + w) - 8*N*w ∧
    (∑ i, ∑ j, p i j * (d i j)^2) =
      64*(N^2 - n*m^2 + w) - 128*N*w + 32*N*m*w + 32*w^2 := by sorry

theorem regression {I : Type} [Fintype I] (p : I → I → ℝ) (q z f : I → ℝ) (l : ℝ)
    (hs : ∀ i j, p i j = p j i)
    (hd : ∀ i, ∑ j, p i j * (z j - z i) = -l * q i * z i) :
    (∑ i, ∑ j, p i j * (z j-z i) * (f j-f i)) =
      2*l * ∑ i, q i * z i * f i := by sorry

theorem flipPair {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ) (j : ℕ)
    (T : Board V) (x y : V) (hd : Disjoint A B) (hx : x ∈ A) (hy : y ∈ B)
    (hl : layer A B s j T) (hf : forward T x y) :
    layer A B s (j+1) (turn x y T) ∧ back (turn x y T) x y ∧
      turn y x (turn x y T) = T := by sorry

theorem outSteps {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ) (n : ℝ)
    (j : ℕ) (T : Board V) (hr : room A B s n) (hl : layer A B s j T)
    (hj : 256 * (j:ℝ) ≤ n) :
    n^2 ≤ 64 * ∑ x ∈ A, ∑ y ∈ B, (if forward T x y then (1:ℝ) else 0) := by sorry

theorem backSteps {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ)
    (j : ℕ) (T : Board V) (hl : layer A B s j T) :
    (∑ x ∈ A, ∑ y ∈ B, (if back T x y then (1:ℝ) else 0)) = (j:ℝ)^2 := by sorry

theorem rare {V : Type} [DecidableEq V] (A B : Finset V) (s : V → ℝ) (n : ℝ)
    (F : ℕ → Finset (Board V)) (k : ℕ) (hd : Disjoint A B) (hr : room A B s n)
    (hF : ∀ j T, T ∈ F j ↔ layer A B s j T) (hk : 256 * (k:ℝ) ≤ n) :
    1024^k * ((F 0).card : ℝ) ≤ (F k).card := by sorry

theorem excess {I : Type} [Fintype I] (q u : I → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (hu : ∀ i, 0 ≤ u i) (hp : ∑ i, u i = 1) (hq : ∑ i, q i = 1)
    (hm : ∀ i, q i ≤ (1+d) * u i) :
    distance u q ≤ d := by sorry

theorem lower {I S : Type} [Fintype I] [Fintype S] [DecidableEq S]
    (f : I → S) (w : S → ℝ) (E : Finset I) (q u r : I → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hq : ∀ i, 0 ≤ q i) (hw : ∀ i, r i = w (f i) * q i)
    (he : ∀ s, (∑ i ∈ E with f i = s, q i) ≤ b * ∑ i with f i = s, q i) :
    (∑ i ∈ E, (u i - q i)) ≤ distance u r + b * distance r u + b * distance u q := by sorry

theorem budget (n t m f b h c z : ℕ) (ht : t ≤ n) (hm : 2*m+n = n^2)
    (hf : 2*f+n+2*n*t = n^2+t^2+t) (hb : 3*b ≤ m + 2*f)
    (hk : 3*(h+c)+1 ≤ n+3*z) :
    (h+c)*t + b ≤ m+n*z := by sorry

theorem cancel (h c t m b : ℕ) (ha : (h+c)*t + b ≤ m) :
    ticket h c t m b = (1-1/(2:ℝ)^h) * (1/2)^m := by sorry

theorem uniform (G : Type) {X : Type} [Group G] [MulAction G X] [Fintype G] [Fintype X]
    (x : X) (t b : G → ℕ) (h c m : ℕ)
    (ha : ∀ (y : MulAction.orbit G x) (g : MulAction.stabilizer G (y:X)),
      (h+c)*t g + b g ≤ m) :
    (∑ y : MulAction.orbit G x, ∑ g : MulAction.stabilizer G (y:X),
      ticket h c (t g) m (b g)) =
      Fintype.card G * ((1-1/(2:ℝ)^h) * (1/2)^m) := by sorry

end ScoreOrbitsChallenge
