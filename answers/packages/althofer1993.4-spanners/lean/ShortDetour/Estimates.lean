module

public import ShortDetour.Certificates

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ShortDetour



/-- Exponential moment bound for an exploration increment. See `lem:clock`. -/
theorem clock (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    1 ≤ (1-x) * Real.exp (x+2*x^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x+2*x^2))
    (by linarith : 0 ≤ 1-x))
  nlinarith [mul_nonneg (mul_nonneg hx hx) (show 0 ≤ 1-2*x by linarith)]

/-- A marked position in the exponential sum. See `lem:simplex`. -/
theorem simplex (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    (∑ j ∈ range N, ((j:ℝ)+1) * x^j / (j.factorial:ℝ)) ≤
      (x+1)*Real.exp x := by
  cases N with
  | zero => simp; positivity
  | succ N =>
    have g : (∑ j ∈ range (N+1), (j:ℝ)*x^j/(j.factorial:ℝ)) =
        x * (∑ j ∈ range N, x^j/(j.factorial:ℝ)) := by
      rw [sum_range_succ', mul_sum]
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      apply sum_congr rfl
      intro j _
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hp : 0 < ((j+1:ℕ):ℝ) := by positivity
      field_simp
    simp only [add_mul, one_mul, add_div, sum_add_distrib, g]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx N) hx)
      (Real.sum_le_exp_of_nonneg hx (N+1))

/-- Length deviation in a bounded threshold window. See `lem:split`. -/
theorem split (L x q : ℝ) (hq : 0 < q) (K : ℝ)
    (h : |q*x-L| ≤ K) : |x - L/q| ≤ K/q := by
  rw [show x-L/q = (q*x-L)/q by field_simp, abs_div, abs_of_pos hq]
  exact div_le_div_of_nonneg_right h hq.le

/-- Weighted correction from the signed count in a window. See `thm:truncation`. -/
theorem truncation {ι : Type} (s : Finset ι) (f g : ι → ℝ) (L q K : ℝ)
    (hq : 0 < q) (h : ∀ i ∈ s, |q*f i-L| ≤ K) :
    |(∑ i ∈ s, f i*g i) - L/q*(∑ i ∈ s, g i)| ≤ K/q*(∑ i ∈ s, |g i|) := by
  rw [mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (split L (f i) q hq K (h i hi)) (abs_nonneg _)

/-- Scaling of diagonal, intersecting and disjoint pair error bounds. See `lem:variance`. -/
theorem variance (n A B C : ℝ) (hn : 0 < n) :
    (n^2*A/n + n^3*B/n^2 + n^4*C/n^2)/n^2 = A/n + B/n + C := by
  field_simp

/-- A distinct witness cycle for each omission bounds savings. See `lem:cycles`. -/
theorem cycles {E C : Type} (d : Finset E) (u : Finset C) (f : E → C)
    (hv : ∀ e ∈ d, f e ∈ u) (hi : ∀ e ∈ d, ∀ i ∈ d, f e = f i → e = i) :
    d.card ≤ u.card := by
  exact card_le_card_of_injOn f hv hi

end ShortDetour
