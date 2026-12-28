module

public import GibbsGrid.Defs

@[expose] public section
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section

namespace GibbsGrid



/-- The weights telescope at the first strict sublevel containing the gap. See `lem:telescoping`. -/
theorem telescope (x y : ℝ) (J : ℕ) :
    kernel x J y = weight x (min ⌊y⌋₊ J : ℕ) := by
  induction J with
  | zero => simp [kernel]
  | succ J ih =>
    unfold kernel at ih ⊢
    rw [sum_range_succ]
    by_cases hy : y < ((J+1 : ℕ) : ℝ)
    · have hf := (Nat.floor_lt' (a := y) (Nat.succ_ne_zero J)).2 hy
      rw [min_eq_left (Nat.lt_succ_iff.mp hf)] at ih
      rw [min_eq_left hf.le]
      unfold step diff at ih ⊢
      rw [Set.indicator_of_mem (show y ∈ Set.Iio ((J+1 : ℕ) : ℝ) from hy)]
      linarith
    · have hf := le_of_not_gt (mt (Nat.floor_lt' (a := y) (Nat.succ_ne_zero J)).1 hy)
      rw [min_eq_right (le_trans (Nat.le_succ J) hf)] at ih
      rw [min_eq_right hf]
      unfold step at ih ⊢
      rw [Set.indicator_of_notMem (show y ∉ Set.Iio ((J+1 : ℕ) : ℝ) from hy)]
      linarith

lemma weight_pos (x y : ℝ) : 0 < weight x y := Real.exp_pos _

lemma outside_nonneg (x y : ℝ) : 0 ≤ outside x y := by
  unfold outside
  rw [Set.indicator_apply]
  split
  · exact (weight_pos _ _).le
  · exact le_rfl

lemma rounded_bound (x y : ℝ) (J : ℕ) :
    weight x (min ⌊y⌋₊ J : ℕ) ≤ Real.exp 1 * weight 0 y + Real.exp (-(J : ℝ)) := by
  by_cases h : ⌊y⌋₊ ≤ J
  · rw [min_eq_left h]
    apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
    unfold weight
    rw [← Real.exp_add, Real.exp_le_exp]
    have ht := Nat.lt_floor_add_one y
    have hn : 0 ≤ (⌊y⌋₊ : ℝ) := by positivity
    have ha := le_max_right x (⌊y⌋₊ : ℝ)
    have hb : max 0 y ≤ (⌊y⌋₊ : ℝ)+1 := max_le (by linarith) ht.le
    linarith
  · rw [min_eq_right (le_of_not_ge h)]
    apply le_add_of_nonneg_of_le (mul_nonneg (Real.exp_pos _).le (weight_pos _ _).le)
    exact Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))

/-- A rounded gap sandwiches the tilted tail up to explicit errors. See `lem:bounds`. -/
theorem bounds (x y : ℝ) (J : ℕ) (hx : 0 ≤ x) :
    outside x y ≤ kernel x J y ∧
    kernel x J y ≤ Real.exp 1 * outside (x/2) y +
      Real.exp (-(x/2)) * weight 0 y + Real.exp (-(J : ℝ)) := by
  rw [telescope]
  constructor
  · unfold outside
    by_cases hy : x ≤ y
    · rw [Set.indicator_of_mem (show y ∈ Set.Ici x from hy)]
      unfold weight
      rw [Real.exp_le_exp, neg_le_neg_iff, max_eq_right (hx.trans hy)]
      apply max_le hy
      exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (hx.trans hy))
    · rw [Set.indicator_of_notMem (show y ∉ Set.Ici x from hy)]
      exact (weight_pos _ _).le
  · by_cases hy : x/2 ≤ y
    · unfold outside
      rw [Set.indicator_of_mem (show y ∈ Set.Ici (x/2) from hy)]
      have h := rounded_bound x y J
      have hp := mul_pos (Real.exp_pos (-(x/2))) (weight_pos 0 y)
      linarith
    · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
      apply le_add_of_nonneg_of_le (mul_nonneg (Real.exp_pos _).le (outside_nonneg _ _))
      unfold weight
      rw [← Real.exp_add, Real.exp_le_exp]
      have h : max 0 y ≤ x/2 := max_le (by linarith) (le_of_not_ge hy)
      linarith [le_max_left x ((min ⌊y⌋₊ J : ℕ) : ℝ)]

end GibbsGrid
