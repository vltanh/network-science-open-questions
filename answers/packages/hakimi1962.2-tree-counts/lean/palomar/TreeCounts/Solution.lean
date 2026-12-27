module

public import TreeCounts.Gap

public section

open Matrix TreeCounts
open scoped Classical

namespace TreeCountsChallenge

variable {V : Type*} [Fintype V] [DecidableEq V] {A G : Matrix V V ℝ}
  {p : V → ℝ} {d : V → ℕ} {h : V} {r : ℕ} {I : Type*} [Fintype I]

theorem normalized_count (hp : ∀ i, 0 < p i) (ha : Feasible p A) (h : V) :
    total p * count h A = (1 - deviation p A).det * (∏ i, p i)^2 := by
  exact TreeCounts.normalized_count hp ha h

theorem round_centre (h : Calibrated p d) :
    ∃ Y, Feasible p Y ∧ Whole Y ∧ energy (deviation p Y) ≤ 4 * pairs V / total p := by
  exact TreeCounts.round_centre h

theorem proximity (hd : Interior d) (h : V) :
    ∃ p, Calibrated p d ∧ Realizes d (centre p) ∧
      (∀ X, Realizes d X → X ≠ centre p → count h X < count h (centre p)) ∧
      (∃ X, Winner d h X) ∧
      (∀ X, Winner d h X → ∀ i j, |X i j - centre p i j| ≤ 18 * pairs V) := by
  exact TreeCounts.proximity hd h

theorem displacement {h : V} (hc : Calibrated p d) (ha : Winner d h A)
    (ht : 72 * pairs V ≤ total p) :
    ∃ r : V × Bool → ℕ, Function.Injective r ∧ (∀ i, r i < 2 * Fintype.card V) ∧
      (∑ i, ∑ j, |(r (i,true) : ℝ)-r (j,false)| * |A i j - centre p i j|) ≤
        64 * Fintype.card V * pairs V := by
  exact TreeCounts.displacement hc ha ht

theorem no_perturbation (ha : Minimizes d h A) (hp : 0 < count h A)
    (hg : G.IsHermitian) (hw : Whole G) (hz : ∀ i, ∑ j, G i j = 0)
    (hb : ∀ i j, |G i j| ≤ A i j) : G = 0 := by
  exact TreeCounts.no_perturbation ha hp hg hw hz hb

theorem transfer {a b c e : ℝ} (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (hab : a ≤ b) (hcb : c ≤ b) :
    let t := min a c
    quad (a-t) (b+t) (c-t) (e+t) < quad a b c e := by
  exact TreeCounts.transfer ha hc he hab hcb

theorem split_iff (hh : ∀ i, d i ≤ d h) (ht : ∑ i, d i = 2*(d h+r)) :
    Split d h r ↔ ∃ S, h ∉ S ∧ Balanced d S ∧ Balanced d Sᶜ := by
  exact TreeCounts.split_iff hh ht

theorem superincreasing (hn : ¬Split d h r) :
    ∃ f : V, ∀ i, i ≠ h → i ≠ f → 2*d i ≤ r →
      ∀ S : Finset V, h ∉ S → i ∉ S → f ∉ S → (∀ j ∈ S, d j ≤ d i) →
      (∑ j ∈ S, d j) < d i := by
  exact TreeCounts.superincreasing hn

omit [Fintype V] [DecidableEq V] in
theorem large_card {S : Finset V} (ht : (∑ j ∈ S, d j) ≤ 2*r)
    (hl : ∀ j ∈ S, r < 2*d j) : S.card ≤ 3 := by
  exact TreeCounts.large_card ht hl

theorem triple_weight (x y z : ℝ) :
    triple (x+y) (x+z) (y+z) = x*y+x*z+y*z := by
  exact TreeCounts.triple_weight x y z

theorem triple_gap {j : I → ℕ} (hj : ∀ i, j i ≤ 3)
    (ht : ∑ i, j i = Fintype.card I) (hf : ∃ i, j i ≠ 1) :
    (21:ℝ)/16 ≤ ∏ i, penalty (j i) := by
  exact TreeCounts.triple_gap hj ht hf

end TreeCountsChallenge
