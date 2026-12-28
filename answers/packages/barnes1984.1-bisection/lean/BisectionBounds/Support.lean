module

public import BisectionBounds.Split

@[expose] public section
open Finset
noncomputable section

namespace BisectionBounds

private lemma threshold (m : ℕ) (hm : 0 < m) (u : Vec) :
    ∃ s c, Balanced (2 * m) s ∧ ∀ j < 2 * m,
      (c ≤ u j ∧ s j = 1) ∨ (u j ≤ c ∧ s j = -1) := by
  obtain ⟨S, hs, hc, htop⟩ := topHalf m u
  obtain ⟨i, hi, hmin⟩ := exists_min_image S u (card_pos.mp (by omega))
  let s : Vec := fun j => if j ∈ S then 1 else -1
  refine ⟨s, u i, ⟨fun j _ => ?_, ?_⟩, fun j hj => ?_⟩
  · unfold s
    split <;> norm_num
  · have h : ∑ j ∈ S, s j = m := by
      calc
        _ = ∑ _ ∈ S, (1 : ℝ) := sum_congr rfl fun j hj => ite_eq_left hj
        _ = m := by simp [hc]
    have h' : ∑ j ∈ range (2 * m) \ S, s j = -(m : ℝ) := by
      calc
        _ = ∑ _ ∈ range (2 * m) \ S, (-1 : ℝ) :=
          sum_congr rfl fun j hj => ite_eq_right (mem_sdiff.mp hj).2
        _ = -(m : ℝ) := by
          rw [sum_const, card_sdiff_of_subset hs, hc, card_range,
            show 2 * m - m = m by omega]
          simp
    rw [← sum_sdiff hs, h, h', neg_add_cancel]
  · by_cases hj' : j ∈ S
    · exact Or.inl ⟨hmin j hj', ite_eq_left hj'⟩
    · have hnot : j ∉ S.erase i := fun h => hj' (mem_of_mem_erase h)
      have hmax := htop (insert j (S.erase i))
        (insert_subset (mem_range.mpr hj) (Subset.trans (erase_subset i S) hs))
        (by rw [card_insert_of_notMem hnot, card_erase_of_mem hi, hc]; omega)
      rw [sum_insert hnot] at hmax
      exact Or.inr ⟨by linarith [sum_erase_add S u hi], ite_eq_right hj'⟩

private lemma scalar (m : ℕ) (u w : Vec) (R : ℝ) (hm : 0 < m)
    (hw : ∑ j ∈ range (2 * m), w j = 0) (h : ∀ j < 2 * m, |w j| ≤ R) :
    ∃ s, Balanced (2 * m) s ∧ inn (2 * m) u w ≤ R * inn (2 * m) u s := by
  obtain ⟨s, c, hs, hcut⟩ := threshold m hm u
  refine ⟨s, hs, ?_⟩
  have hp : ∑ j ∈ range (2 * m), (u j * w j - c * w j) ≤
      ∑ j ∈ range (2 * m), (R * (u j * s j) - R * (c * s j)) := by
    apply sum_le_sum
    intro j hj
    obtain ⟨hl, hu⟩ := abs_le.mp (h j (mem_range.mp hj))
    rcases hcut j (mem_range.mp hj) with ⟨hc, hj'⟩ | ⟨hc, hj'⟩
    · rw [hj']
      nlinarith
    · rw [hj']
      nlinarith
  simp only [sum_sub_distrib, ← mul_sum, hs.2, hw, mul_zero, sub_zero] at hp
  exact hp

/-- A balanced sign dominates a planar projection. See `lem:support`. -/
theorem support (m : ℕ) (u x y : Vec) (hm : 0 < m) (hc : Circle (2 * m) x y) :
    ∃ s, Balanced (2 * m) s ∧
      (inn (2 * m) u x) ^ 2 + (inn (2 * m) u y) ^ 2 ≤ (inn (2 * m) u s) ^ 2 := by
  let n := 2 * m
  let a := inn n u x
  let b := inn n u y
  let R := Real.sqrt (a ^ 2 + b ^ 2)
  let w : Vec := fun j => a * x j + b * y j
  have hsq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have htot : ∑ j ∈ range (2 * m), w j = 0 := by
    simp [w, sum_add_distrib, ← mul_sum, hc.2.1, hc.2.2]
  have hpoint (j : ℕ) (hj : j < 2 * m) : |w j| ≤ R := by
    have h : w j ^ 2 + (a * y j - b * x j) ^ 2 =
        (a ^ 2 + b ^ 2) * (x j ^ 2 + y j ^ 2) := by unfold w; ring
    rw [hc.1 j hj, mul_one] at h
    have h' : w j ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (a * y j - b * x j)]
    simpa [abs_of_nonneg hR] using sq_le_sq.mp h'
  obtain ⟨s, hs, hmax⟩ := scalar m u w R hm htot hpoint
  have hid : inn n u w = R ^ 2 := by
    rw [hsq]
    calc
      _ = a * inn n u x + b * inn n u y := by
        unfold inn
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by unfold w; ring
      _ = a ^ 2 + b ^ 2 := by change a * a + b * b = _; ring
  refine ⟨s, hs, ?_⟩
  change inn n u w ≤ R * inn n u s at hmax
  rw [hid] at hmax
  change a ^ 2 + b ^ 2 ≤ (inn n u s) ^ 2
  nlinarith [sq_nonneg (R - inn n u s)]

end BisectionBounds
