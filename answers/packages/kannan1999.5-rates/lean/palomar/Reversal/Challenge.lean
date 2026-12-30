module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Reversal

variable {V I : Type}

def bottom (q : I → ℝ) (a : ℝ) := (∀ i, a ≤ q i) ∧ ∃ i, q i = a

def gap (a C : ℝ) := a / (2*C)

/-- Labels at opposite ends of an edge correspond by a permutation. -/
structure Frame (V I : Type) where
  go : V → I → V
  turn : V → I → (I ≃ I)
  back : ∀ x i, go (go x i) (turn x i i) = x
  label : ∀ x i, turn (go x i) (turn x i i) (turn x i i) = i
  square : ∀ x i j, i ≠ j → go (go x i) (turn x i j) = go (go x j) (turn x j i)

def edge (a b : ℝ) := a * (Real.log a - Real.log b)

variable [Fintype I]

def walk (S : Frame V I) (f : V → ℝ) (x : V) :=
  ((Fintype.card I : ℝ) * f x + ∑ i, f (S.go x i)) / (2*Fintype.card I)

def around (S : Frame V I) (f : V → ℝ) (x : V) (i : I) :=
  edge (f x) (f (S.go x i))

variable [Fintype V]

def cost (S : Frame V I) (f : V → ℝ) := ∑ x, ∑ i, around S f x i

def raw (f : V → ℝ) := ∑ x, f x * Real.log (f x)

def totalSign (h : I → V → ℝ) (x : V) := ∑ i, h i x

def moment (p g : V → ℝ) := ∑ x, p x * g x

def law (p : V → ℝ) := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def variation (p q : V → ℝ) := (∑ x, |p x - q x|) / 2

/-- Each distinguished sign toggles with probability 1/(2B), at most one per step. -/
structure Flips (p : V → V → ℝ) (h : I → V → ℝ) (B : ℝ) : Prop where
  pos : 2 ≤ B
  pmf : ∀ x, law (p x)
  sign : ∀ i x, (h i x)^2 = 1
  rule : ∀ x (g : ℝ → ℝ),
    2*B * (moment (p x) (fun y => g (totalSign h y)) - g (totalSign h x)) =
      ∑ i, (g (totalSign h x - 2*h i x) - g (totalSign h x))

def row (p : V → V → ℝ) (x : V) : ℕ → V → ℝ
  | 0 => fun y => if y = x then 1 else 0
  | t+1 => fun y => ∑ z, row p x t z * p z y

end Reversal
-- END SHARED DEFINITIONS

open Reversal
open scoped Classical BigOperators

namespace ReversalChallenge

theorem diagonal (a b c d : ℝ) :
    (a-c)^2+(b-d)^2+(a-b+c-d)^2 = (a-b)^2+(b-c)^2+(c-d)^2+(d-a)^2 := by sorry

theorem compareRates {X : Type} (A B : X → ℝ) (a b C D r W : ℝ)
    (cp : 0 < C) (dn : 0 ≤ D) (rn : 0 ≤ r)
    (base : bottom A a) (mixed : bottom (fun x => A x + r*B x) b)
    (forms : ∀ x, 0 ≤ B x ∧ B x ≤ W*A x)
    (parity : ∃ x, A x = 2*C ∧ B x = 0) :
    gap a (C+r*D) ≤ gap b (C+r*D) ∧
    gap b (C+r*D) ≤ gap (min ((1+r*W)*a) (2*C)) (C+r*D) ∧
    (gap a C < gap b (C+r*D) ↔
      ∀ x, r*(D*a-C*B x) < C*(A x-a)) := by sorry

theorem tangent (a b u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    a*(Real.log u - Real.log v + 1) - (u/v)*b ≤ edge a b := by sorry

theorem localStep {V I : Type} [Fintype I] [Nonempty I] (S : Frame V I)
    (f : V → ℝ) (hf : ∀ x, 0 < f x) (x : V) (i : I) :
    (2*Fintype.card I : ℝ) * around S (walk S f) x i ≤
    ∑ j, if j = i then 0 else
      around S f x i + around S f (S.go x j) (S.turn x j i) := by sorry

theorem decay {V I : Type} [Fintype I] [Nonempty I] [Fintype V] (S : Frame V I)
    (f : V → ℝ) (hf : ∀ x, 0 < f x) :
    (Fintype.card I : ℝ) * cost S (walk S f) ≤
      (Fintype.card I - 1 : ℝ) * cost S f := by sorry

theorem dissipation {V I : Type} [Fintype I] [Nonempty I] [Fintype V] (S : Frame V I)
    (f : V → ℝ) (hf : ∀ x, 0 < f x) :
    2*(Fintype.card I : ℝ) * (raw f - raw (walk S f)) ≤ cost S f := by sorry

theorem budget {V I : Type} [Fintype I] [Nonempty I] [Fintype V] (S : Frame V I)
    (f : V → ℝ) (hf : ∀ x, 0 < f x) (t : ℕ) :
    2*(raw f - raw ((walk S)^[t] f)) ≤ cost S f - cost S ((walk S)^[t] f) := by sorry

theorem moments {V I : Type} [Fintype I] [Fintype V] (p : V → V → ℝ)
    (h : I → V → ℝ) (B : ℝ) (rules : Flips p h B) (x : V)
    (start : ∀ i, h i x = 1) (t : ℕ) :
    let u := (Fintype.card I : ℝ) * (1 - 1/B)^t
    law (row p x t) ∧ moment (row p x t) (totalSign h) = u ∧
    moment (row p x t) (fun y => (totalSign h y-u)^2) ≤ Fintype.card I := by sorry

theorem obstruction {V I : Type} [Fintype I] [Fintype V] (p : V → V → ℝ)
    (h : I → V → ℝ) (B : ℝ) (rules : Flips p h B) (x : V)
    (start : ∀ i, h i x = 1) (t : ℕ) (q : V → ℝ) (hq : law q)
    (variance : moment q (fun y => (totalSign h y)^2) ≤ Fintype.card I) :
    ((Fintype.card I : ℝ) * (1 - 1/B)^t)^2 * (1 - variation (row p x t) q) ≤
      4 * Fintype.card I := by sorry

end ReversalChallenge
