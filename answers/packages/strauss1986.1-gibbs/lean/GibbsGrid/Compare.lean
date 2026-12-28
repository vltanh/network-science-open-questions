module

public import GibbsGrid.Kernel

@[expose] public section
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section

namespace GibbsGrid



lemma int_weight (μ : Measure ℝ) [IsProbabilityMeasure μ] : Integrable (weight 0) μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono'
  · exact (Real.continuous_exp.comp
      (((continuous_const (y := (0 : ℝ))).max continuous_id).neg)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (weight_pos _ _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))

lemma int_outside (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    Integrable (outside x) μ :=
  (int_weight μ).indicator measurableSet_Ici

lemma int_step (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (j : ℕ) :
    Integrable (step x j) μ :=
  (integrable_const _).indicator measurableSet_Iio

lemma int_kernel (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (J : ℕ) :
    Integrable (kernel x J) μ :=
  (integrable_const (weight x J)).add
    (integrable_finsetSum (range J) (fun j _ => int_step μ x j))

lemma tail_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ tail μ x :=
  integral_nonneg (fun y => outside_nonneg x y)

lemma tail_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {x y : ℝ} (h : x ≤ y) :
    tail μ y ≤ tail μ x := by
  apply integral_mono (int_outside μ y) (int_outside μ x)
  intro z
  by_cases hy : y ≤ z
  · unfold outside
    rw [Set.indicator_of_mem (show z ∈ Set.Ici y from hy),
      Set.indicator_of_mem (show z ∈ Set.Ici x from h.trans hy)]
  · have he : outside y z = 0 :=
      Set.indicator_of_notMem (show z ∉ Set.Ici y from hy) _
    rw [he]
    exact outside_nonneg _ _

lemma tail_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    tail μ x ≤ Z μ := by
  apply integral_mono (int_outside μ x) (int_weight μ)
  intro y
  unfold outside
  rw [Set.indicator_apply]
  split
  · exact le_rfl
  · exact (weight_pos _ _).le

/-- The grid is the null expectation of the rounded kernel. See `lem:average`. -/
theorem average (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (J : ℕ) :
    (∫ y, kernel x J y ∂μ) = grid μ x J := by
  unfold kernel grid
  rw [integral_add (integrable_const _)
    (integrable_finsetSum (range J) (fun j _ => int_step μ x j)),
    integral_const, probReal_univ, one_smul,
    integral_finsetSum (range J) (fun j _ => int_step μ x j)]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold step vol
  rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul]

/-- Integration compares the two tails. See `lem:comparison`. -/
theorem comparison (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (J : ℕ)
    (hx : 0 ≤ x) :
    tail μ x ≤ grid μ x J ∧
    grid μ x J ≤ Real.exp 1 * tail μ (x/2) +
      Real.exp (-(x/2)) * Z μ + Real.exp (-(J : ℝ)) := by
  rw [← average]
  constructor
  · exact integral_mono (int_outside μ x) (int_kernel μ x J) (fun y => (bounds x y J hx).1)
  · have h₁ := (int_outside μ (x/2)).const_mul (Real.exp 1)
    have h₂ := (int_weight μ).const_mul (Real.exp (-(x/2)))
    have h₃ := integrable_const (μ := μ) (Real.exp (-(J : ℝ)))
    have h₄ : Integrable (fun y => Real.exp 1 * outside (x/2) y +
        Real.exp (-(x/2)) * weight 0 y) μ := h₁.add h₂
    have h := integral_mono (int_kernel μ x J) (h₄.add h₃)
      (fun y => (bounds x y J hx).2)
    simp only [Pi.add_apply, integral_add h₄ h₃, integral_add h₁ h₂,
      integral_const_mul, integral_const, probReal_univ, one_smul] at h
    exact h

/-- The denominator has a sharper pointwise comparison. See `lem:baseline`. -/
theorem baseline (μ : Measure ℝ) [IsProbabilityMeasure μ] (J : ℕ) :
    Z μ ≤ grid μ 0 J ∧
    grid μ 0 J ≤ Real.exp 1 * Z μ + Real.exp (-(J : ℝ)) := by
  rw [← average]
  constructor
  · apply integral_mono (int_weight μ) (int_kernel μ 0 J)
    intro y
    rw [telescope]
    unfold weight
    rw [Real.exp_le_exp, neg_le_neg_iff]
    apply max_le (le_max_left _ _)
    apply le_trans (Nat.cast_le.mpr (min_le_left _ _))
    by_cases hy : 0 ≤ y
    · exact (Nat.floor_le hy).trans (le_max_right _ _)
    · rw [Nat.floor_of_nonpos (le_of_not_ge hy), Nat.cast_zero]
      exact le_max_left _ _
  · have h₁ := (int_weight μ).const_mul (Real.exp 1)
    have h₂ := integrable_const (μ := μ) (Real.exp (-(J : ℝ)))
    have h := integral_mono (int_kernel μ 0 J) (h₁.add h₂)
      (fun y => by rw [telescope]; exact rounded_bound 0 y J)
    simp only [Pi.add_apply, integral_add h₁ h₂,
      integral_const_mul, integral_const, probReal_univ, one_smul] at h
    exact h

/-- A reference sublevel bounds the contribution above the cutoff. See `lem:stopping`. -/
theorem stopping (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℝ)
    (hm : 0 ≤ m) (hv : 0 < vol μ (m/4)) :
    Real.exp (-(cutoff μ m : ℝ)) ≤ Real.exp (-(3*m/4)) * Z μ := by
  have h₁ : vol μ (m/4) * Real.exp (-(m/4)) ≤ Z μ := by
    have h := integral_mono
      ((integrable_const (μ := μ) (Real.exp (-(m/4)))).indicator
        (measurableSet_Iio (a := m/4))) (int_weight μ) (fun y => by
          rw [Set.indicator_apply]
          split
          · rename_i hy
            apply Real.exp_le_exp.mpr
            exact neg_le_neg (max_le (by linarith) (Set.mem_Iio.mp hy).le)
          · exact (weight_pos _ _).le)
    rw [integral_indicator_const _ measurableSet_Iio, smul_eq_mul] at h
    exact h
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
  have hc : m - Real.log (vol μ (m/4)) ≤ (cutoff μ m : ℝ) := Nat.le_ceil _
  calc
    _ ≤ Real.exp (-(3*m/4) + (Real.log (vol μ (m/4)) + -(m/4))) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_add, Real.exp_add, Real.exp_log hv]

end GibbsGrid
