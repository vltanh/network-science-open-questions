module

public import MayerRatios.QuantRatio
public import Mathlib.Analysis.SpecificLimits.Normed

/-! Activity radius and convergence on either side of the critical circle. -/

@[expose] public section

namespace MayerRatios.Quant

open Filter Topology Finset
open scoped BigOperators Classical

noncomputable section


private theorem ratioLimit {b : ℕ → ℝ} {K R : ℝ} {N : ℕ}
    (hR : 0 < R) (hK : 0 < K)
    (h : ∀ n : ℕ, N ≤ n → |-R * (b (n+2) / b (n+1)) - 1| ≤
       K * Real.log (n+2:ℝ) / Real.sqrt (n+1:ℝ)) :
    Tendsto (fun n => b (n+2) / b (n+1)) atTop (𝓝 (-R⁻¹)) := by
  have ht : Tendsto (fun n : ℕ => -R * (b (n+2) / b (n+1))) atTop (𝓝 1) := by
    have hz : Tendsto (fun n : ℕ => 2*K * (Real.log (n+1:ℝ) / Real.sqrt (n+1:ℝ)))
        atTop (𝓝 0) := by simpa using logScale.const_mul (2*K)
    refine tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz)
    filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hn'
    rw [Real.dist_eq]
    refine (h n hn).trans ?_
    have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn'
    have h₂ := Real.log_le_log (show (0:ℝ) < n+2 by positivity)
      (show (n+2:ℝ) ≤ (n+1:ℝ)^2 by nlinarith)
    rw [Real.log_pow, Nat.cast_ofNat] at h₂
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by linarith only [mul_le_mul_of_nonneg_left h₂ hK.le]) (by positivity)
  have hmul := ht.const_mul (-R⁻¹)
  rw [mul_one] at hmul
  refine hmul.congr fun n => ?_
  field_simp

private theorem seriesRatio {b : ℕ → ℝ} {R : ℝ}
    (hR : 0 < R)
    (h : Tendsto (fun n => b (n+2) / b (n+1)) atTop (𝓝 (-R⁻¹)))
    {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun n => ‖(b (n+1) : ℂ) * z^(n+1)‖ / ‖(b n : ℂ) * z^n‖)
      atTop (𝓝 (‖z‖ / R)) := by
  have h₀ : Tendsto (fun n => b (n+1) / b n) atTop (𝓝 (-R⁻¹)) :=
    (tendsto_add_atTop_iff_nat 1).mp h
  have h₁ := h₀.norm.mul_const ‖z‖
  rw [norm_neg, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_eq_div] at h₁
  refine h₁.congr fun n => ?_
  simp only [norm_div, norm_mul, Complex.norm_real, norm_pow, pow_succ]
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [mul_comm (‖z‖^n), ← mul_assoc, mul_div_mul_right _ _ (pow_ne_zero _ hp.ne')]
  ring

/-- The exponential growth and signed ratio identify the open disk of convergence. -/
theorem activityLaw
    (hInitial : ∀ {d : ℕ}, 0 < d → ∀ {f : Space d → ℝ}, Repulsive f →
      rooted f 0 = 1 ∧ rooted f 1 = 1 ∧ 9/8 ≤ rooted f 2)
    (hTrees : ∀ {d : ℕ} {f : Space d → ℝ}, Repulsive f →
      (∀ i j, rooted f i * rooted f j ≤ rooted f (i+j)) ∧
      (∀ n : ℕ, 2 ≤ n →
        rooted f n ≤ ∑ i ∈ splitSizes n, ((n:ℝ)-i+1) * rooted f i * rooted f (n-i)))
    (hCurvature : ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, ∀ d : ℕ, 0 < d → ∀ f : Space d → ℝ,
      Repulsive f → ∀ n : ℕ, N ≤ n →
      (rooted f (n+1))^2 ≤ Real.exp (A / (n+1:ℝ)) * rooted f n * rooted f (n+2))
    (hCap : ∀ {d : ℕ} {f : Space d → ℝ}, Repulsive f → ∀ n : ℕ,
      rooted f n ≤ Real.exp (n+1:ℝ))
    {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) :
    0 < radius f ∧
    Tendsto (fun n => mayer f (n+2) / mayer f (n+1)) atTop (𝓝 (-(radius f)⁻¹)) ∧
    (∀ z : ℂ, ‖z‖ < radius f → Summable (fun n => (mayer f n : ℂ) * z^n)) ∧
    (∀ z : ℂ, radius f < ‖z‖ → ¬Summable (fun n => (mayer f n : ℂ) * z^n)) := by
  have hm : 0 < mass f := hf.pos
  have hg : 0 < growth f := Real.exp_pos _
  have hR : 0 < radius f := inv_pos.mpr (mul_pos hm hg)
  obtain ⟨K,hK,N,h⟩ := universalRatio hInitial hTrees hCurvature hCap
  have ht := ratioLimit hR hK (h d hd f hf)
  refine ⟨hR, ht, ?_, ?_⟩
  · intro z hz
    by_cases hz₀ : z = 0
    · subst z
      apply summable_of_ne_finset_zero (s := {0})
      intro n hn
      simp only [mem_singleton] at hn
      simp [zero_pow hn]
    refine summable_of_ratio_test_tendsto_lt_one ((div_lt_one hR).mpr hz) ?_
      (seriesRatio hR ht hz₀)
    have hr := (growthBounds hInitial hTrees hCurvature hCap hd hf).2.2.1
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hp := zero_lt_one.trans_le (hr k).1
    rw [mayer]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hm.ne')) hp.ne')
        (by positivity))) (pow_ne_zero _ hz₀)
  · intro z hz
    have hz₀ := norm_pos_iff.mp (hR.trans hz)
    exact not_summable_of_ratio_test_tendsto_gt_one ((one_lt_div hR).mpr hz)
      (seriesRatio hR ht hz₀)

end

end MayerRatios.Quant
