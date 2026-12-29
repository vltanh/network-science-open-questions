module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TreeOrder

variable {I J : Type} [Fintype I] [Fintype J]

def spin (q : Bool) : ℝ := if q then 1 else -1

def Garbles (a b : I → ℝ) (c d : J → ℝ) : Prop :=
  ∃ K : I → Bool → J → Bool → ℝ,
    (∀ i u j v, 0 ≤ K i u j v) ∧
    (∀ i u, ∑ j, (K i u j true + K i u j false) = 1) ∧
    ∀ (s : Bool) j v, (∑ i, ((a i + spin s * b i) * K i true j v +
      (a i - spin s * b i) * K i false j v)) = c j + spin s * spin v * d j

def massA (x y : ℝ) : Fin 4 → ℝ :=
  ![1+3*y+x^2*(3+y), 3*(1-y)*(1+x^2), 1+3*y-x^2*(3+y), 3*(1-y)*(1-x^2)]

def biasA (x y : ℝ) : Fin 4 → ℝ :=
  ![4*x*(1+y), 6*x*(1-y), 2*x*(1-y), 0]

def massB (x w : ℝ) : Fin 3 → ℝ :=
  ![(1+w)^2+4*x^2, 4*(1-w^2), (1+w)^2-4*x^2+2*(1-w)^2]

def biasB (x w : ℝ) : Fin 3 → ℝ :=
  ![4*x*(1+w), 8*x*(1-w), 0]

def Forward (x y w : ℝ) : Prop :=
  Garbles (massA x y) (biasA x y) (massB x w) (biasB x w)

def Reverse (x y w : ℝ) : Prop :=
  Garbles (massB x w) (biasB x w) (massA x y) (biasA x y)

end TreeOrder
-- END SHARED DEFINITIONS

open TreeOrder
open scoped Classical

namespace TreeOrderChallenge

theorem filling {I J : Type} [Fintype I] [Fintype J] (a b : I → ℝ) (c d : J → ℝ)
    (R : I → J → ℝ) (hR : ∀ i j, 0 ≤ R i j) (hr : ∀ i, ∑ j, R i j ≤ 1)
    (hm : ∀ j, ∑ i, a i * R i j ≤ c j) (hb : ∀ j, ∑ i, b i * R i j = d j)
    (he : ∑ i, a i = ∑ j, c j) (hp : 0 < ∑ i, a i * (1 - ∑ j, R i j)) :
    Garbles a b c d := by sorry

theorem testing {I J : Type} [Fintype I] [Fintype J] (a b : I → ℝ) (c d : J → ℝ)
    (p q : ℝ) (f : J → ℝ) (u : I → ℝ) (h : Garbles a b c d)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hu : ∀ i, 0 ≤ u i)
    (hpos : ∀ i, p*b i - q*a i ≤ u i) (hneg : ∀ i, -p*b i - q*a i ≤ 0) :
    ∑ j, (p*d j - q*c j) * f j ≤ ∑ i, u i := by sorry

theorem necessary (x y w : ℝ) (hx : 0 < x) (hy : x^2 < y) (hw : y ≤ w)
    (ht : w < 1) (h : Forward x y w) :
    0 ≤ w^2 - y + x^2*(1 + y - 2*w) := by sorry

theorem reverseImpossible (x y w : ℝ) (hx : 0 < x) (hy : x^2 < y) (hw : y ≤ w)
    (ht : w < 1) : ¬ Reverse x y w := by sorry

theorem simulation (x y w : ℝ) (hx : 0 < x) (hy : x^2 < y) (hw : y ≤ w)
    (ht : w < 1) (hs : y ≤ w^2) : Forward x y w := by sorry

theorem threshold (h a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hb : b < h) :
    (∀ t : ℝ, 0 < t → t < 1 → Forward (t^h) (t^(2*(h-a))) (t^(2*(h-b)))) ↔
      h + a ≤ 2*b := by sorry

end TreeOrderChallenge
