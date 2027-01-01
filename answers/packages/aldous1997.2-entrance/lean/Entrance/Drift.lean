module

public import Entrance.Queue

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Entrance

variable {V : Type} [Fintype V]

lemma expBound (z : ℝ) : (z+1) * Real.exp (-z) ≤ 1 := by
  rw [Real.exp_neg]
  exact mul_inv_le_one_of_le₀ (Real.add_one_le_exp _) (Real.exp_pos _).le

private lemma minHalf {z : ℝ} (hz : 0 ≤ z) : min z 1 ≤ 2 * (1 - Real.exp (-z)) := by
  have h := expBound z
  rcases le_total z 1 with h1 | h1
  · rw [min_eq_left h1]
    apply le_of_mul_le_mul_left _ (show 0 < z+1 by linarith)
    nlinarith
  · rw [min_eq_right h1]
    nlinarith [Real.exp_pos (-z)]

/-- The second difference controls the cubic and linear parts of the weight array. See `lem:curvature`. -/
theorem curvature (I : Type) [Fintype I] (y : I → ℝ) (q : ℝ)
    (hy : ∀ i, 0 ≤ y i) :
    size y ≤ 4 * (2 * drift y q 1 - drift y q 2) := by
  have hd : 2 * drift y q 1 - drift y q 2 =
      ∑ i, y i * (1 - Real.exp (-y i))^2 := by
    unfold drift
    rw [mul_sub, mul_one, show 2 * q = q * 2 by ring, sub_sub_sub_cancel_right,
      mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [one_mul, show -(2*y i) = -y i + -y i by ring, Real.exp_add]
    ring
  rw [hd,mul_sum]
  unfold size
  refine sum_le_sum fun i _ => ?_
  have p := pow_le_pow_left₀ (le_min (hy i) zero_le_one) (minHalf (hy i)) 2
  linarith [mul_le_mul_of_nonneg_left p (hy i)]

private lemma driftLine (y : V → ℝ) (q u : ℝ) (hy : ∀ i, 0 ≤ y i)
    (hl : 0 ≤ u) (hr : u ≤ 1) : u * drift y q 1 ≤ drift y q u := by
  unfold drift
  rw [mul_sub, mul_sum, mul_one, mul_comm u q]
  refine sub_le_sub ?_ le_rfl
  refine sum_le_sum fun i _ => ?_
  rw [one_mul]
  have h := convexOn_exp.2 (Set.mem_univ (-y i)) (Set.mem_univ 0)
    hl (sub_nonneg.mpr hr) (show u + (1-u) = 1 by ring)
  simp only [smul_eq_mul,mul_zero,add_zero, Real.exp_zero,mul_one, mul_neg] at h
  linarith [mul_le_mul_of_nonneg_left h (hy i)]

/-- A low point in the middle interval controls the scale through the endpoint test. See `lem:curvature`. -/
theorem driftTest (I : Type) [Fintype I] (y : I → ℝ) (q u e K : ℝ)
    (hy : ∀ i, 0 ≤ y i) (he : 0 ≤ e) (hk : 0 ≤ K)
    (hu : 1/2 ≤ u) (hv : u ≤ 1)
    (hd : drift y q u ≤ e) (ht : -K-e ≤ drift y q 2) :
    |drift y q 1| + size y ≤ 5*K + 22*e := by
  have h := curvature I y q hy
  have hh : 0 ≤ size y := sum_nonneg fun i _ =>
    mul_nonneg (hy i) (sq_nonneg _)
  have hb : drift y q 1 ≤ 2 * e := by
    have ha := driftLine y q u hy (by linarith) hv
    by_contra! h1
    nlinarith
  rcases le_total 0 (drift y q 1) with hm | hm
  · rw [abs_of_nonneg hm]
    linarith
  · rw [abs_of_nonpos hm]
    linarith

end Entrance
