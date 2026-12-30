module

public import TailCut.Trace

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace TailCut


private lemma energyMono {I : Type} [Fintype I] {u v z : I → ℝ}
    (hz : ∀ i, 0 ≤ z i) (h : ∀ i, u i ≤ v i) : energy u z ≤ energy v z :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hz i)

/-- Successive lower and upper completions enclose the full energy. See `thm:bracket`. -/
theorem bracket {I : Type} [Fintype I] (l z : I → ℝ) (s t : Finset I)
    (hst : s ⊆ t) (hz : ∀ i, 0 ≤ z i) (a b H : ℝ) (hab : a ≤ b)
    (hs : ∀ i ∉ s, a ≤ l i ∧ l i ≤ H) (ht : ∀ i ∉ t, b ≤ l i) :
    energy (filled s l a) z ≤ energy (filled t l b) z ∧
    energy (filled t l b) z ≤ energy l z ∧
    energy l z ≤ energy (filled t l H) z ∧
    energy (filled t l H) z ≤ energy (filled s l H) z := by
  refine ⟨energyMono hz ?_, energyMono hz ?_, energyMono hz ?_, energyMono hz ?_⟩
  · intro i
    by_cases hi : i ∈ s
    · simp [filled,hi,hst hi]
    by_cases hj : i ∈ t
    · simpa [filled,hi,hj] using (hs i hi).1
    simpa [filled,hi,hj] using hab
  · intro i
    by_cases hi : i ∈ t
    · simp [filled,hi]
    simpa [filled,hi] using ht i hi
  · intro i
    by_cases hi : i ∈ t
    · simp [filled,hi]
    simpa [filled,hi] using (hs i (mt (@hst i) hi)).2
  · intro i
    by_cases hi : i ∈ s
    · simp [filled,hi,hst hi]
    by_cases hj : i ∈ t
    · simpa [filled,hi,hj] using (hs i hi).2
    simp [filled,hi,hj]

private lemma scaledMono {I : Type} [Fintype I] {u v z : I → ℝ} {a b : ℝ}
    (hz : ∀ i, 0 ≤ z i) (h : ∀ i, a*u i ≤ b*v i) :
    a * energy u z ≤ b * energy v z := by
  unfold energy
  simp only [Finset.mul_sum, ← mul_assoc]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (hz i)

/-- The completed optimum has a multiplicative cut guarantee. See `thm:approximation`. -/
theorem approximation {I : Type} [Fintype I] (l x y : I → ℝ) (s : Finset I)
    (a b H : ℝ) (ha : 0 < a) (hh : 0 < H) (hab : a ≤ b)
    (hl : ∀ i, 0 ≤ l i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hs : ∀ i ∉ s, a ≤ l i ∧ l i ≤ b)
    (opt : energy (filled s l H) x ≤ energy (filled s l H) y) :
    min a H * energy l x ≤ max b H * energy l y := by
  have u : 0 < min a H := lt_min ha hh
  have v : 0 < max b H := ha.trans_le (hab.trans (le_max_left _ _))
  have upper : H * energy l x ≤ max b H * energy (filled s l H) x := by
    apply scaledMono hx
    intro i
    by_cases hi : i ∈ s
    · simpa [filled,hi] using mul_le_mul_of_nonneg_right (le_max_right b H) (hl i)
    simp only [filled,ite_eq_right hi]
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_right ((hs i hi).2.trans (le_max_left _ _)) hh.le
  have lower : min a H * energy (filled s l H) y ≤ H * energy l y := by
    apply scaledMono hy
    intro i
    by_cases hi : i ∈ s
    · simpa [filled,hi] using mul_le_mul_of_nonneg_right (min_le_right a H) (hl i)
    simp only [filled,ite_eq_right hi]
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hs i hi).1) hh.le
  apply le_of_mul_le_mul_left _ hh
  linarith only [mul_le_mul_of_nonneg_left upper u.le, mul_le_mul_of_nonneg_left lower v.le,
    mul_le_mul_of_nonneg_left opt (mul_pos u v).le]

end TailCut
