module

public import ExcursionMax.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ExcursionMax



/-- The shift of the parameter telescopes over concatenated lengths. See `lem:split`. -/
theorem split (t x y : ℝ) : F t (x+y) = F t x + F (t-x) y := by
  unfold F
  ring

/-- The drift penalty is nondecreasing. See `lem:mono`. -/
theorem monotonicity (t a b : ℝ) (hab : a ≤ b) : F t a ≤ F t b := by
  unfold F
  nlinarith [mul_nonneg (sub_nonneg.mpr hab)
    (add_nonneg (sq_nonneg (b-a)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sq_nonneg (a+b-2*t))))]

/-- The exponential tilt separates into quadratic terms. See `lem:tilt`. -/
theorem tilt (z m : ℝ) : z * m ≤ 3 * z ^ 2 / 20 + 5 * m ^ 2 / 3 := by
  nlinarith [sq_nonneg (3*z-10*m)]

/-- A cubic lower bound keeps explicit dependence on the drift. See `lem:drift`. -/
theorem drift (t s : ℝ) (hs : 0 ≤ s) : 19 * s^3 / 120 - C t ≤ F t s := by
  unfold F C
  have h := mul_nonneg (sq_nonneg (s - 40 * max t 0))
    (show 0 ≤ s + 20 * max t 0 by positivity)
  nlinarith [mul_nonneg (sq_nonneg t) hs, mul_le_mul_of_nonneg_right (le_max_left t 0) (sq_nonneg s)]

private lemma cubes (x : ℕ → ℝ) (n : ℕ) (hx : ∀ i < n, 0 ≤ x i) :
    (∑ i ∈ range n, (x i)^3) ≤ (∑ i ∈ range n, x i)^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∀ i < n, 0 ≤ x i := fun i hi => hx i (Nat.lt_succ_of_lt hi)
    have hs : 0 ≤ ∑ i ∈ range n, x i := sum_nonneg fun i hi => h i (mem_range.mp hi)
    have hn := hx n n.lt_succ_self
    rw [sum_range_succ, sum_range_succ]
    nlinarith [ih h, mul_nonneg hs (sq_nonneg (x n)),
      mul_nonneg hn (sq_nonneg (∑ i ∈ range n, x i))]

/-- The complete product of tilted weights retains cubic decay. See `thm:envelope`. -/
theorem envelope (t : ℝ) (x y : ℕ → ℝ) (n : ℕ)
    (hx : ∀ i < n, 0 ≤ x i)
    (hy : ∀ i < n, y i ≤ 3 * (x i)^3 / 20) :
    Real.exp (-F t (∑ i ∈ range n, x i)) * (∏ i ∈ range n, Real.exp (y i)) ≤
      Real.exp (C t) * (∏ i ∈ range n, Real.exp (-(x i)^3 / 120)) := by
  have hs : 0 ≤ ∑ i ∈ range n, x i := sum_nonneg fun i hi => hx i (mem_range.mp hi)
  have hy' : (∑ i ∈ range n, y i) ≤ ∑ i ∈ range n, 3 * (x i)^3 / 20 :=
    sum_le_sum fun i hi => hy i (mem_range.mp hi)
  simp_rw [div_eq_mul_inv] at hy' ⊢
  rw [← sum_mul, ← mul_sum] at hy'
  rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    ← sum_mul, sum_neg_distrib]
  linarith [cubes x n hx, drift t _ hs]

end ExcursionMax
