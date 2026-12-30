module

public import ThetaRatio.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaRatio



/-- The bivariate Gaussian quadratic penalty above the threshold. See `lem:gaussian`. -/
theorem gaussianBarrier (x y t r : ℝ) (ht : 0 ≤ t) (hx : t ≤ x)
    (hy : t ≤ y) (hr : 0 ≤ r) :
    2 * r * t^2 * (1 + r) ≤ r^2 * (x^2 + y^2) + 2 * r * x * y := by
  have htt : t * t ≤ x * y := mul_le_mul hx hy ht (ht.trans hx)
  have hx2 := mul_le_mul hx hx ht (ht.trans hx)
  have hy2 := mul_le_mul hy hy ht (ht.trans hy)
  nlinarith only [mul_le_mul_of_nonneg_left htt hr,
    mul_le_mul_of_nonneg_left hx2 (sq_nonneg r),
    mul_le_mul_of_nonneg_left hy2 (sq_nonneg r)]

/-- The sparse Ramsey inequality excludes the proposed small density. See `lem:density`. -/
theorem densityTest (q a T E z : ℝ) (hq : 0 < q) (ha : 0 < a)
    (ht : 0 ≤ T) (he : E ≤ T) (hz : z ≤ T + E + 9) :
    30 * (q / (4096 * a * (1 + T))) * z * a < 4 * q := by
  have ht1 : 0 < 1 + T := by linarith
  have hz' : 30 * z < 4 * 4096 * (1 + T) := by linarith
  have hq' := mul_lt_mul_of_pos_left hz' hq
  field_simp
  linarith

/-- Expected edge mass from a density bound on all sufficiently large outcomes. See `lem:mass`. -/
theorem edgeMass {n : ℕ} (p s e : Fin n → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hs : ∑ i, p i * s i = 2) (he : ∀ i, 0 ≤ e i)
    (h : ∀ i, 1 ≤ s i → d * (s i)^2 / 2 ≤ e i) :
    d ≤ ∑ i, p i * e i := by
  calc
    d = d * ((∑ i, p i * s i) - ∑ i, p i) := by rw [hs, hn]; ring
    _ = ∑ i, p i * (d * (s i - 1)) := by
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hp i)
      by_cases h1 : 1 ≤ s i
      · exact le_trans (by nlinarith [mul_nonneg hd (sq_nonneg (s i - 1))]) (h i h1)
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hd (by linarith)) (he i)

end ThetaRatio
