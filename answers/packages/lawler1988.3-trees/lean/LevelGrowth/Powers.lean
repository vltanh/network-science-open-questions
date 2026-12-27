module

public import LevelGrowth.Rounding

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace LevelGrowth

variable {α σ : Type}

private theorem power_diffs (A β : ℝ) (hA : 0 < A) (hβ : 0 < β) (h₁ : β ≤ 1) (n : ℕ) :
    delta (fun k => A * (k : ℝ) ^ β) (n + 1) ≤ delta (fun k => A * (k : ℝ) ^ β) n := by
  have hc := (Real.concaveOn_rpow hβ.le h₁).2
    (show (n : ℝ) ∈ Set.Ici 0 from Nat.cast_nonneg n)
    (show ((n : ℝ) + 1 + 1) ∈ Set.Ici 0 from by change 0 ≤ _; positivity)
    (show (0 : ℝ) ≤ 1/2 from by norm_num) (show (0 : ℝ) ≤ 1/2 from by norm_num)
    (by norm_num)
  simp only [smul_eq_mul] at hc
  rw [show (1 / 2 : ℝ) * n + 1 / 2 * (n + 1 + 1) = n + 1 by ring] at hc
  unfold delta
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hc hA.le]

private theorem error_le (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    ((q : ℝ) ^ n - 1) / (q - 1) ≤ (q : ℝ) ^ n := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < q - 1)]
  exact (sub_le_self _ zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (by linarith))

/-- Positive exponents at most one follow from concave interpolation. See `thm:fractional`. -/
theorem fractional (q : ℕ) (hq : 2 ≤ q) (A β : ℝ) (hA : 0 < A)
    (hβ : 0 < β) (h₁ : β ≤ 1) :
    ∃ c, Realizes q c ∧
      Tendsto (fun n : ℕ => (c n : ℝ) / ((q : ℝ) ^ n * (n : ℝ) ^ β)) atTop (𝓝 A) := by
  let f (k : ℕ) := A * (k : ℝ) ^ β
  have hm (n : ℕ) : 0 ≤ delta f n := by
    apply sub_nonneg.mpr
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ n) hβ.le) hA.le
  obtain ⟨c, hr, hh⟩ := roundProfile q hq f hm (power_diffs A β hA hβ h₁)
  refine ⟨c, hr, ?_⟩
  have he : Tendsto (fun n : ℕ => A + 2 / (n : ℝ) ^ β) atTop (𝓝 A) := by
    have hl : Tendsto (fun n : ℕ => (n : ℝ) ^ β) atTop atTop :=
      (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
    simpa using (hl.const_div_atTop 2).const_add A
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := A)) he ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by positivity : 0 < (q : ℝ) ^ n * (n : ℝ) ^ β)]
    apply le_trans _ (hh n).1
    simp only [f, Nat.cast_zero, Real.zero_rpow hβ.ne', mul_zero, sub_zero]
    linarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) q) n]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n : ℝ) ^ β := by positivity
    rw [div_le_iff₀ (by positivity : 0 < (q : ℝ) ^ n * (n : ℝ) ^ β)]
    apply le_trans (hh n).2
    simp only [f, Nat.cast_zero, Real.zero_rpow hβ.ne', mul_zero, sub_zero]
    have hh' : 2 / (n : ℝ) ^ β * ((q : ℝ) ^ n * (n : ℝ) ^ β) = 2 * (q : ℝ) ^ n := by
      field_simp
    linarith only [error_le q hq n, hh']

end LevelGrowth
