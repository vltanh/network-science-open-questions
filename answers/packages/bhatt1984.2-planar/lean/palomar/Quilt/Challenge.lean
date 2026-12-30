module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Quilt

/-- A recursive region with mass g², port load p, reserve e and coefficient d. -/
structure Cell where
  g : ℝ
  p : ℝ
  e : ℝ
  d : ℝ
  hg : 0 ≤ g
  hp : 0 ≤ p
  he : 0 ≤ e
  cap : 16 * e ≤ g^2
  lo : 1 ≤ d
  hi : d ≤ 2

/-- Cost of exposed contacts. -/
def charge (a : Cell) : ℝ := a.p * a.g + a.p^2

/-- Area potential. -/
def area (a : Cell) : ℝ := a.d * a.g^2 + a.e + charge a

/-- Data at a split. Heavy pieces have mass v². Separator contacts total at most k.
The reserve pays z and the decrease in the coefficient pays t. -/
structure Fork where
  a : Cell
  b : Cell
  c : Cell
  v : ℝ
  k : ℝ
  z : ℝ
  t : ℝ
  ha : 0 < a.g
  hv : 0 ≤ v
  hk : 0 ≤ k
  hz : 0 ≤ z
  ht : 0 ≤ t
  heavy : v = 0 ∨ a.g ≤ 6*v
  pay : b.e + c.e + z ≤ a.e
  small : 10000 * k^2 ≤ z
  mixed : 10000 * k * a.g ≤ t + z
  mass : b.g^2 + c.g^2 + v^2 ≤ a.g^2
  left : 8*b.g^2 ≤ 5*a.g^2
  right : 8*c.g^2 ≤ 5*a.g^2
  debit : b.d = c.d
  time : t = (a.d - b.d) * a.g^2
  load : b.p + c.p ≤ a.p + 2*k
  split : a.g ≤ a.p → b.p ≤ 5*a.p/8 + 2*k ∧ c.p ≤ 5*a.p/8 + 2*k

/-- Budget used at a split. -/
def debit (f : Fork) : ℝ := f.t + f.v^2 + f.z + charge f.a

/-- Thickness required in the shorter direction. -/
def width (f : Fork) : ℝ := f.v + f.k + f.a.p

/-- A binary dissection with certified mass and contact bounds. -/
inductive Plan : Cell → Type where
  | stop (a : Cell) : Plan a
  | cut (f : Fork) (l : Plan f.b) (r : Plan f.c) : Plan f.a

/-- A rectangle with sufficient area and aspect ratio at most one hundred. -/
def room (a : Cell) (x y : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ x ≤ 100*y ∧ y ≤ 100*x ∧ 10^12 * area a ≤ x*y

/-- Trim both dimensions in proportion and cut the longer one. Every node
has bounded aspect ratio. Each margin accommodates the node's width. -/
def fits : {a : Cell} → Plan a → ℝ → ℝ → Prop
  | _, .stop a, x, y => room a x y
  | _, .cut f l r, x, y =>
    room f.a x y ∧ ∃ δ u : ℝ, 0 ≤ δ ∧ δ < 1 ∧ 0 < u ∧ u < 1 ∧
      width f ≤ δ * min x y ∧
      fits l (u * ((1-δ) * max x y)) ((1-δ) * min x y) ∧
      fits r ((1-u) * ((1-δ) * max x y)) ((1-δ) * min x y)

end Quilt
-- END SHARED DEFINITIONS

open Quilt
open scoped Classical

namespace QuiltChallenge

theorem signBalance {I : Type} [Fintype I] (x y : I → ℝ) :
    ∃ s : I → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      (∑ i, s i * x i)^2 + (∑ i, s i * y i)^2 ≤ ∑ i, (x i^2 + y i^2) := by sorry

theorem splitWeights {I : Type} [Fintype I] (x y : I → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ 32*x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ 32*y i ≤ 1)
    (sx : ∑ i, x i ≤ 1) (sy : ∑ i, y i ≤ 1) :
    ∃ s : I → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      (∀ e : ℝ, e = 1 ∨ e = -1 →
        (∑ i, (1+e*s i)*x i/2) ≤ 5/8 ∧ (∑ i, (1+e*s i)*y i/2) ≤ 5/8) := by sorry

theorem portBound (f : Fork) :
    100 * (charge f.b + charge f.c) ≤ 97 * charge f.a + 10 * (f.t + f.z) := by sorry

theorem areaBound (f : Fork) :
    area f.b + area f.c + 3/100 * debit f ≤ area f.a ∧
    area f.b ≤ 98/100 * area f.a ∧ area f.c ≤ 98/100 * area f.a := by sorry

theorem stripBound (f : Fork) :
    width f * (2*f.a.g + f.a.p) ≤ 20 * debit f ∧
    area f.a ≤ (2*f.a.g + f.a.p)^2 := by sorry

theorem allocation (f : Fork) :
    ∃ δ u : ℝ, 0 ≤ δ ∧ δ < 1 ∧ 1/100 ≤ u ∧ u ≤ 99/100 ∧
      width f ≤ 20000 * δ * (2*f.a.g + f.a.p) ∧
      area f.b ≤ u * ((1-δ)^2 * area f.a) ∧
      area f.c ≤ (1-u) * ((1-δ)^2 * area f.a) := by sorry

theorem dissect {a : Cell} (t : Plan a) (x y : ℝ)
    (h : room a x y) : fits t x y := by sorry

theorem weightedLevels (h : ℕ) :
    ∑ i ∈ range (h+1), (3/4:ℝ)^i * ((i:ℝ)+1) ≤ 16 := by sorry

theorem tailLower (h : ℕ) (w : ℕ → ℝ) (A W : ℝ)
    (ha : 0 < A)
    (ht : ∀ i ≤ h, w i + A * ((h:ℝ)-i)^2 ≤ W)
    (hw : 33 * A * ((h:ℝ)+1) ≤ ∑ i ∈ range (h+1), (3/4:ℝ)^i * w i) :
    A * ((h:ℝ)+1)^2 ≤ W := by sorry

end QuiltChallenge
