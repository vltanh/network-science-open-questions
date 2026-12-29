module

public import DyadScores.Witness

public section
open Finset
open DyadScores
open scoped Classical

namespace DyadScoresChallenge

theorem feasible {V : Type} (H L : V → V → Prop) :
    (∃ E, Legal H L E) ↔ Legal H L (Relation.EqvGen H) := by
  exact DyadScores.feasible H L

theorem forced {V : Type} (H L : V → V → Prop)
    (h : ∃ E, Legal H L E) (i j : V) :
    (∀ E, Legal H L E → E i j) ↔ Relation.EqvGen H i j := by
  exact DyadScores.forced H L h i j

theorem split {V : Type} (H L : V → V → Prop)
    (h : ∃ E, Legal H L E) (i j : V) :
    (∀ E, Legal H L E → ¬ E i j) ↔ Apart H L i j := by
  exact DyadScores.split H L h i j

theorem row {V : Type} [Fintype V] (w r : V → ℝ) (x n q : ℝ)
    (hn : 2 < n) (hc : (Fintype.card V : ℝ) = n - 1)
    (hw : ∑ i, w i = x) (hr : ∑ i, r i = (n - 1) * q - x) :
    ∑ i, residual n q x (r i) (w i) = 0 := by
  exact DyadScores.row w r x n q hn hc hw hr

theorem leverage (n : ℝ) (hn : 2 < n) :
    residual n (2/(n-1)) 1 1 1 = (n-3)/(n-1) := by
  exact DyadScores.leverage n hn

theorem scalar (n q a b c : ℝ) (hn : 2 < n) :
    (∃ t, residual n q (b-1) (c-1) 0 < t ∧ t ≤ residual n q (a-1) (a-1) 1) ↔
      2*a < n-2+b+c := by
  exact DyadScores.scalar n q a b c hn

theorem tetrad (n q a b c d x y z w : ℝ) :
    residual n q a c x - residual n q b c y -
    (residual n q a d z - residual n q b d w) = x-y-(z-w) := by
  exact DyadScores.tetrad n q a b c d x y z w

theorem classValue (a b c ab ac bc : ℝ) (h₁ : ab = a+b) (h₂ : ac = a+c)
    (h₃ : bc = b+c) : a = (ab+ac-bc)/2 := by
  exact DyadScores.classValue a b c ab ac bc h₁ h₂ h₃

theorem offset {V : Type} [Fintype V] [Nonempty V] (d e : V → ℝ) (a b : ℝ) :
    centered (fun i => d i + a) (fun i => e i + b) = centered d e := by
  exact DyadScores.offset d e a b

theorem step {V : Type} [Fintype V] [Nonempty V] (d e : V → ℝ) (j : V) (s : ℝ)
    (he : ∀ i, |e i| ≤ 1) (hs : |s| ≤ 1) :
    |centered (fun i => d i + if i = j then s else 0) e - centered d e| ≤ 2 := by
  exact DyadScores.step d e j s he hs

theorem signal {V : Type} [Fintype V] (d : V → ℝ) (x y gap : ℝ)
    (h : ∑ i, d i = gap * (x - y))
    (hh : ∑ i, d i * d i = gap^2 * (x + y)) :
    centered d d = fit (Fintype.card V) x y gap := by
  exact DyadScores.signal d x y gap h hh

theorem floorBound (m x y gap r : ℝ)
    (hr : 0 ≤ r) (hx : r ≤ x) (hy : r ≤ y)
    (hm : x+y ≤ m) (hp : 0 < m) :
    2 * r * gap^2 ≤ fit m x y gap := by
  exact DyadScores.floorBound m x y gap r hr hx hy hm hp

theorem decision {V I : Type} (A M : V → V → I → ℝ) (B : V → V → Prop) (b : ℝ)
    (h : ∀ i j k, |A i j k - M i j k| ≤ b)
    (he : ∀ i j, B i j → ∀ k, M i j k = 0) :
    (∀ i j, B i j → matchRows A b i j) ∧
    ((∀ i j, ¬ B i j → ∃ k, 2*b < M i j k) → matchRows A b = B) := by
  exact DyadScores.decision A M B b h he

end DyadScoresChallenge
