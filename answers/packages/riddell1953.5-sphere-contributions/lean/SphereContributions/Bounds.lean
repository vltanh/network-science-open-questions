module

public import SphereContributions.Mesh

/-! Uniform relative error at a prescribed shrinking mesh. -/

@[expose] public section

namespace SphereContributions

open Finset MeasureTheory
open scoped BigOperators Classical Pointwise

noncomputable section

private theorem product_bound {δ z : ℝ} {k : ℕ} (hz : 0 ≤ z) (hs : z < 1)
    (hδ : 0 ≤ δ) (hd : δ ≤ 1) (hk : k*z ≤ δ/2) :
    1 - δ ≤ (1-z)^k ∧ (1+z)^k ≤ 1+δ := by
  have low : 1-δ/2 ≤ (1-z)^k := by
    have b := one_add_mul_le_pow (a := -z) (by linarith) k
    rw [← sub_eq_add_neg] at b
    linarith
  have tot : (1+z)^k * (1-δ/2) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left low (show 0 ≤ (1+z)^k by positivity))
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  constructor
  · linarith
  · rw [← mul_le_mul_iff_left₀ (show 0 < 1-δ/2 by linarith)]
    nlinarith

theorem spacing_pos (n : ℕ) : 0 < spacing n := by
  unfold spacing
  positivity

theorem spacing_small (n : ℕ) : 2 * spacing n < 1 := by
  unfold spacing
  have : 0 ≤ (n : ℝ) := by positivity
  field_simp
  nlinarith

/-- Finite relative estimate, including edge counts with zero mass. -/
theorem mesh_error (n m : ℕ) :
    |meshSum n m (spacing n) - contribution n m| ≤
      (1 / ((n : ℝ) + 1)) * contribution n m := by
  have h := uniform_mesh n m (spacing_pos n) (spacing_small n)
  have hs : ((3*n : ℕ) : ℝ) * (2*spacing n) ≤ (1/((n : ℝ)+1))/2 := by
    unfold spacing
    push_cast
    field_simp
    linarith
  have hd : 1/((n : ℝ)+1) ≤ 1 := by
    field_simp
    simp
  have b := product_bound (by have := spacing_pos n; positivity)
    (spacing_small n) (by positivity) hd hs
  have b1 := (mul_le_mul_of_nonneg_right b.1 (contribution_nonneg n m)).trans h.1
  have b2 := h.2.trans (mul_le_mul_of_nonneg_right b.2 (contribution_nonneg n m))
  rw [abs_le]
  constructor <;> linarith

/-- Relative errors tend to zero uniformly over all edge sequences. -/
theorem mesh_relative (m : ℕ → ℕ) :
    Filter.Tendsto
      (fun n => (meshSum n (m n) (spacing n) - contribution n (m n)) / contribution n (m n))
      Filter.atTop (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simp only [sub_zero, Real.norm_eq_abs, abs_div, abs_of_nonneg (contribution_nonneg _ _)]
  rcases (contribution_nonneg n (m n)).eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    positivity
  · exact (div_le_iff₀ hp).mpr (mesh_error n (m n))

end

end SphereContributions
