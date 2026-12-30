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
