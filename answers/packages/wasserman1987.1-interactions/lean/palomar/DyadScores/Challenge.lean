module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.GCongr


@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace DyadScores

variable {V : Type}

def Legal (H L E : V → V → Prop) :=
  Equivalence E ∧ (∀ x y, H x y → E x y) ∧ (∀ x y, L x y → ¬ E x y)

def Apart (H L : V → V → Prop) (i j : V) :=
  ∃ x y, L x y ∧ ((Relation.EqvGen H x i ∧ Relation.EqvGen H y j) ∨
    (Relation.EqvGen H x j ∧ Relation.EqvGen H y i))

def residual (n q x y w : ℝ) := w - (x + y - q) / (n - 2)

def centered [Fintype V] (d e : V → ℝ) :=
  (∑ i, d i * e i) - (∑ i, d i) * (∑ i, e i) / (Fintype.card V : ℝ)

def fit (m x y gap : ℝ) := gap^2 * (x + y - (x-y)^2 / m)

def matchRows {I : Type} (A : V → V → I → ℝ) (b : ℝ) (i j : V) :=
  ∀ k, |A i j k| ≤ b

end DyadScores
-- END SHARED DEFINITIONS

open DyadScores
open scoped Classical

namespace DyadScoresChallenge

theorem feasible {V : Type} (H L : V → V → Prop) :
    (∃ E, Legal H L E) ↔ Legal H L (Relation.EqvGen H) := by sorry

theorem forced {V : Type} (H L : V → V → Prop)
    (h : ∃ E, Legal H L E) (i j : V) :
    (∀ E, Legal H L E → E i j) ↔ Relation.EqvGen H i j := by sorry

theorem split {V : Type} (H L : V → V → Prop)
    (h : ∃ E, Legal H L E) (i j : V) :
    (∀ E, Legal H L E → ¬ E i j) ↔ Apart H L i j := by sorry

theorem row {V : Type} [Fintype V] (w r : V → ℝ) (x n q : ℝ)
    (hn : 2 < n) (hc : (Fintype.card V : ℝ) = n - 1)
    (hw : ∑ i, w i = x) (hr : ∑ i, r i = (n - 1) * q - x) :
    ∑ i, residual n q x (r i) (w i) = 0 := by sorry

theorem leverage (n : ℝ) (hn : 2 < n) :
    residual n (2/(n-1)) 1 1 1 = (n-3)/(n-1) := by sorry

theorem scalar (n q a b c : ℝ) (hn : 2 < n) :
    (∃ t, residual n q (b-1) (c-1) 0 < t ∧ t ≤ residual n q (a-1) (a-1) 1) ↔
      2*a < n-2+b+c := by sorry

theorem tetrad (n q a b c d x y z w : ℝ) :
    residual n q a c x - residual n q b c y -
    (residual n q a d z - residual n q b d w) = x-y-(z-w) := by sorry

theorem classValue (a b c ab ac bc : ℝ) (h₁ : ab = a+b) (h₂ : ac = a+c)
    (h₃ : bc = b+c) : a = (ab+ac-bc)/2 := by sorry

theorem offset {V : Type} [Fintype V] [Nonempty V] (d e : V → ℝ) (a b : ℝ) :
    centered (fun i => d i + a) (fun i => e i + b) = centered d e := by sorry

theorem step {V : Type} [Fintype V] [Nonempty V] (d e : V → ℝ) (j : V) (s : ℝ)
    (he : ∀ i, |e i| ≤ 1) (hs : |s| ≤ 1) :
    |centered (fun i => d i + if i = j then s else 0) e - centered d e| ≤ 2 := by sorry

theorem signal {V : Type} [Fintype V] (d : V → ℝ) (x y gap : ℝ)
    (h : ∑ i, d i = gap * (x - y))
    (hh : ∑ i, d i * d i = gap^2 * (x + y)) :
    centered d d = fit (Fintype.card V) x y gap := by sorry

theorem floorBound (m x y gap r : ℝ)
    (hr : 0 ≤ r) (hx : r ≤ x) (hy : r ≤ y)
    (hm : x+y ≤ m) (hp : 0 < m) :
    2 * r * gap^2 ≤ fit m x y gap := by sorry

theorem decision {V I : Type} (A M : V → V → I → ℝ) (B : V → V → Prop) (b : ℝ)
    (h : ∀ i j k, |A i j k - M i j k| ≤ b)
    (he : ∀ i j, B i j → ∀ k, M i j k = 0) :
    (∀ i j, B i j → matchRows A b i j) ∧
    ((∀ i j, ¬ B i j → ∃ k, 2*b < M i j k) → matchRows A b = B) := by sorry

end DyadScoresChallenge
