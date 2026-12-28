module

public import GibbsGrid.Compare

@[expose] public section
open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section

namespace GibbsGrid



/-- The normalized grid detects the tilted tail at every threshold. See `thm:normalized`. -/
theorem normalized (μ : Measure ℝ) [IsProbabilityMeasure μ] (x m : ℝ) (J : ℕ)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hz : 0 < Z μ)
    (hc : Real.exp (-(J : ℝ)) ≤ Real.exp (-(3*m/4)) * Z μ) :
    prob μ x ≤ (Real.exp 1 + 1) * ratio μ x J ∧
    ratio μ x J ≤ Real.exp 1 * prob μ (x/2) +
      Real.exp (-(x/2)) + Real.exp (-(3*m/4)) := by
  have h := comparison μ x J hx
  have h₀ := baseline μ J
  have hg := (tail_nonneg μ x).trans h.1
  have hp := hz.trans_le h₀.1
  have h₁ : Real.exp (-(3*m/4)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h₂ : grid μ 0 J ≤ (Real.exp 1 + 1) * Z μ := by
    linarith [mul_le_mul_of_nonneg_right h₁ hz.le]
  unfold prob ratio
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ hz hp]
    calc
      _ ≤ grid μ x J * grid μ 0 J := mul_le_mul_of_nonneg_right h.1 hp.le
      _ ≤ grid μ x J * ((Real.exp 1 + 1) * Z μ) := mul_le_mul_of_nonneg_left h₂ hg
      _ = _ := by ring
  · refine (div_le_div_of_nonneg_left hg hz h₀.1).trans ?_
    rw [div_le_iff₀ hz, add_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hz.ne']
    linarith

lemma empty (μ : Measure ℝ) [IsProbabilityMeasure μ] (x a : ℝ)
    (hx : x ≤ a) (hv : vol μ a ≤ 0) (hz : 0 < Z μ) :
    prob μ x = 1 := by
  have hv' : μ (Set.Iio a) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      (le_antisymm hv measureReal_nonneg)
  have ht : tail μ x = Z μ := by
    apply integral_congr_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hv'] with y hy
    have h : a ≤ y := le_of_not_gt (fun h => hy (Set.mem_Iio.mpr h))
    exact Set.indicator_of_mem (show y ∈ Set.Ici x from hx.trans h) _
  unfold prob
  rw [ht, div_self hz.ne']

/-- A null reference sublevel chooses the cutoff and handles empty support. See `thm:measured`. -/
theorem measured (μ : Measure ℝ) [IsProbabilityMeasure μ] (x m : ℝ)
    (hx : 0 ≤ x) (hxm : x ≤ m) (hz : 0 < Z μ) :
    prob μ x ≤ (Real.exp 1 + 1) * test μ m x ∧
    test μ m x ≤ Real.exp 1 * prob μ (x/4) +
      Real.exp (-(x/2)) + Real.exp (-(3*m/4)) := by
  unfold test
  have hm : 0 ≤ m := hx.trans hxm
  by_cases hv : 0 < vol μ (m/4)
  · rw [ite_eq_left hv]
    have h := normalized μ x m (cutoff μ m) hx hm hz (stopping μ m hm hv)
    refine ⟨h.1, h.2.trans ?_⟩
    have ht : prob μ (x/2) ≤ prob μ (x/4) :=
      div_le_div_of_nonneg_right (tail_mono μ (by linarith)) hz.le
    exact add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le) _) _
  · rw [ite_eq_right hv, empty μ (x/4) (m/4) (by linarith) (le_of_not_gt hv) hz]
    have hp : prob μ x ≤ 1 := (div_le_iff₀ hz).mpr (by simpa using tail_le μ x)
    constructor
    · linarith [Real.exp_pos 1]
    · linarith [Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num),
        Real.exp_pos (-(x/2)), Real.exp_pos (-(3*m/4))]

/-- Degeneracy is equivalent to concentration in the grid test. See `thm:criterion`. -/
theorem criterion (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)] (m : ℕ → ℝ)
    (hm : Tendsto m atTop atTop) (hz : ∀ n, 0 < Z (μ n)) :
    concentrates (fun n => prob (μ n)) m ↔
      concentrates (fun n => test (μ n) (m n)) m := by
  constructor
  · intro h ε he he'
    have h₁ := (h (ε/4) (by linarith) (by linarith)).const_mul (Real.exp 1)
    have h₂ := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hm.const_mul_atTop (show 0 < ε/2 by linarith))
    have h₃ := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (hm.const_mul_atTop (show (0 : ℝ) < 3/4 by norm_num))
    have hh := (h₁.add h₂).add h₃
    simp only [mul_zero, add_zero, Function.comp_def] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards [hm.eventually (eventually_ge_atTop 0)] with n hn
      have hx := mul_nonneg he.le hn
      have hxm : ε * m n ≤ m n := by nlinarith
      have hu := (measured (μ n) _ _ hx hxm (hz n)).1
      have hp : 0 ≤ prob (μ n) (ε*m n) :=
        div_nonneg (tail_nonneg _ _) (hz n).le
      exact nonneg_of_mul_nonneg_right (hp.trans hu)
        (add_pos (Real.exp_pos _) zero_lt_one)
    · filter_upwards [hm.eventually (eventually_ge_atTop 0)] with n hn
      have hx := mul_nonneg he.le hn
      have hxm : ε * m n ≤ m n := by nlinarith
      have hu := (measured (μ n) _ _ hx hxm (hz n)).2
      rw [show ε/4 * m n = ε*m n/4 by ring, show ε/2 * m n = ε*m n/2 by ring,
        show (3:ℝ)/4 * m n = 3*m n/4 by ring]
      exact hu
  · intro h ε he he'
    have h₁ := (h ε he he').const_mul (Real.exp 1 + 1)
    rw [mul_zero] at h₁
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
    · exact Eventually.of_forall fun n => div_nonneg (tail_nonneg _ _) (hz n).le
    · filter_upwards [hm.eventually (eventually_ge_atTop 0)] with n hn
      have hx := mul_nonneg he.le hn
      have hxm : ε * m n ≤ m n := by nlinarith
      exact (measured (μ n) _ _ hx hxm (hz n)).1

end GibbsGrid
