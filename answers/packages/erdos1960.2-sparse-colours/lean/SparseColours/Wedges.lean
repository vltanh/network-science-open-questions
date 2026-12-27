module

public import SparseColours.Order

/-! A weighted common-neighbour estimate for ordinary graph class growth. -/

@[expose] public section

namespace SparseColours

open scoped BigOperators Classical

noncomputable section

variable {V : Type*} [Fintype V]
variable (R : V → Finset V) (w : ℕ → ℝ)

def out (x y : V) : ℝ :=
  if y ∈ R x then ((R x).card : ℝ) * w (R x).card else 0

def via (x y : V) : ℝ :=
  if y ∈ R x then ∑ z ∈ R x, w (R y ∩ R z).card else 0

omit [Fintype V] in
theorem via_nonneg (hw : ∀ t, 0 ≤ w t) (x y : V) : 0 ≤ via R w x y := by
  unfold via
  split
  · exact Finset.sum_nonneg (fun _ _ => hw _)
  · exact le_rfl

omit [Fintype V] in
theorem orient (hs : ∀ x y, y ∈ R x ↔ x ∈ R y)
    (ha : Antitone w) (hb : Monotone (fun t : ℕ => (t : ℝ) * w t))
    (x y : V) (h : (R y).card ≤ (R x).card) :
    out R w x y + out R w y x ≤ 2 * via R w x y := by
  by_cases hxy : y ∈ R x
  · have hyx := (hs x y).mp hxy
    simp only [out, via, ite_eq_left hxy, ite_eq_left hyx]
    have hb' := hb h
    have hd : ((R x).card : ℝ) * w (R x).card ≤ ∑ z ∈ R x, w (R y ∩ R z).card := by
      have hi := Finset.sum_le_sum (s := R x)
        (fun z _ => ha (show (R y ∩ R z).card ≤ (R x).card from
          (Finset.card_le_card Finset.inter_subset_left).trans h))
      simpa using hi
    linarith only [hb', hd]
  · have hyx := mt (hs x y).mpr hxy
    simp [out, via, hxy, hyx]

theorem sum_out (x : V) :
    ∑ y, out R w x y = ((R x).card : ℝ)^2 * w (R x).card := by
  unfold out
  rw [← Finset.sum_filter]
  simp [sq, mul_assoc]

theorem sum_via (hs : ∀ x y, y ∈ R x ↔ x ∈ R y) (y : V) :
    ∑ x, via R w x y = ∑ z, ((R y ∩ R z).card : ℝ) * w (R y ∩ R z).card := by
  have h (x : V) : via R w x y =
      ∑ z, if x ∈ R y ∩ R z then w (R y ∩ R z).card else 0 := by
    unfold via
    simp only [Finset.mem_inter, ← hs x]
    by_cases hxy : y ∈ R x
    · simp only [hxy, ite_true, true_and]
      rw [← Finset.sum_filter]
      simp
    · simp [hxy]
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.sum_filter]
  simp [-Finset.mem_inter]

theorem weighted_wedges (hs : ∀ x y, y ∈ R x ↔ x ∈ R y)
    (hw : ∀ t, 0 ≤ w t) (ha : Antitone w)
    (hb : Monotone (fun t : ℕ => (t : ℝ) * w t)) :
    ∑ x, ((R x).card : ℝ)^2 * w (R x).card ≤
      2 * ∑ y, ∑ z, ((R y ∩ R z).card : ℝ) * w (R y ∩ R z).card := by
  have h (x y : V) : out R w x y + out R w y x ≤
      2 * (via R w x y + via R w y x) := by
    rcases le_total (R y).card (R x).card with h | h
    · linarith only [orient R w hs ha hb x y h, via_nonneg R w hw y x]
    · linarith only [orient R w hs ha hb y x h, via_nonneg R w hw x y]
  have h' := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => Finset.sum_le_sum (s := Finset.univ) fun y _ => h x y)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h'
  rw [Finset.sum_comm (f := fun x y => out R w y x),
      Finset.sum_comm (f := fun x y => via R w x y)] at h'
  simp only [sum_out, sum_via R w hs] at h'
  linarith only [h']

end

end SparseColours
