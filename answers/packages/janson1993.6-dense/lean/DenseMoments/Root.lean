module

public import DenseMoments.Defs

@[expose] public section
open Finset Function Filter Topology MeasureTheory
open scoped Classical
noncomputable section

namespace DenseMoments


/-- Tree and kernel centers give the proposed excess and deficiency. See `lem:centers`. -/
theorem centers (c q : ℝ) (hc : c ≠ 0) :
    edges c q = c/2 - 1 + trees c q + vertices c q ∧
    c/2 - 1 + trees c q = ((c-1)^2 - (1-q)^2)/(2*c) ∧
    2*(c/2 - 1 + trees c q) - vertices c q =
      (3*(c-1)^2-3*(1-q)^2-(1-q)*(c-q)^2)/(2*c) := by
  unfold edges trees vertices missing
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

/-- Selection of incident pendant branches marks the remaining degree. See `lem:pendant`. -/
theorem pendant (d h : ℕ) (hh : h ≤ d) (z : ℝ) :
    ∑ k ∈ range (h+1), (h.choose k : ℝ) * (1-z)^k * z^(d-k) = z^(d-h) := by
  have he : (1-z+z)^h = (1:ℝ) := by simp
  conv_rhs => rw [← one_mul (z^(d-h)), ← he, add_pow, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  have hkh : k ≤ h := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [show d-k = (h-k)+(d-h) by omega, pow_add]
  ring

/-- A uniform logarithmic bound for the tree size correction. See `lem:deficit`. -/
theorem deficit (c n d s : ℝ) (hc : 1 ≤ c) (hn : 0 < n)
    (hs : 0 ≤ s) (hd : s ≤ d) (hu : 2*d ≤ n) :
    -(2*c*d^2/n) ≤ (c*n-2*s)*Real.log (1-d/n) + c*d ∧
    (c*n-2*s)*Real.log (1-d/n) + c*d ≤ 2*d^2/n := by
  have hd0 : 0 ≤ d := hs.trans hd
  have hc0 : 0 < c := by linarith
  have hnd : 0 < n-d := by linarith
  have hq : 0 < 1-d/n := by
    rw [show 1-d/n = (n-d)/n by field_simp]
    exact div_pos hnd hn
  have ht : 0 ≤ c*n-2*s := by nlinarith
  constructor
  · have hu' := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hq) ht
    apply le_trans _ (add_le_add_left hu' (c*d))
    rw [show 1-(1-d/n)⁻¹ = -d/(n-d) by field_simp; ring]
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ c*d^2 by positivity) (show 0 ≤ n-2*d by linarith),
      show 0 ≤ n*d*s by positivity]
  · have hu' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hq) ht
    apply le_trans (add_le_add_left hu' (c*d)) _
    field_simp
    nlinarith

/-- A one-step bound at the far end of the rooted tree sum. See `lem:tail`. -/
theorem tailStep (u v : ℝ) :
    u * Real.exp (1-u+v) ≤ Real.exp v := by
  have h : u ≤ Real.exp (u-1) := by linarith [Real.add_one_le_exp (u-1)]
  calc
    _ ≤ Real.exp (u-1) * Real.exp (1-u+v) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- A geometric error envelope bounds the difference of the marked sums. See `lem:sum`. -/
theorem summation (p q : ℕ → ℝ) (C r : ℝ) (hc : 0 ≤ C) (hr : 0 ≤ r) (hu : r < 1)
    (hp : Summable p) (hq : Summable q) (he : ∀ i, |p i - q i| ≤ C*r^i) :
    |(∑' i, p i) - ∑' i, q i| ≤ C/(1-r) := by
  have hg := summable_geometric_of_lt_one hr hu
  have hnorm := (hp.sub hq).norm
  rw [← hp.tsum_sub hq, ← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hnorm).trans
  calc
    _ ≤ ∑' i, |C| * r^i := hnorm.tsum_le_tsum
      (fun i => by simpa only [Real.norm_eq_abs, abs_of_nonneg hc] using he i)
      (hg.mul_left _)
    _ = _ := by rw [hg.tsum_mul_left, tsum_geometric_of_lt_one hr hu, abs_of_nonneg hc, div_eq_mul_inv]

end DenseMoments
