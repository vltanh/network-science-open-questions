module

public import MayerRatios.Cavity

@[expose] public section

namespace MayerRatios.Strict

open Finset Filter Topology
open scoped Classical
noncomputable section

variable {u L : ℕ → ℝ} {x : ℝ}

/-- Finite integral of the logarithmic derivative through index n-1. -/
def logPrefix (L : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ j ∈ range n, (L j / (j+1:ℝ)) * x^(j+1)

lemma logPrefix_deriv (L : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (logPrefix L n) (∑ j ∈ range n, L j * x^j) x := by
  refine HasDerivAt.fun_sum (A := fun j (y : ℝ) => (L j / (j+1:ℝ)) * y^(j+1))
    (u := range n) (A' := fun j => L j * x^j) fun j _ => ?_
  convert (hasDerivAt_pow (j+1) x).const_mul (L j / (j+1:ℝ)) using 1
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma section_deriv (h : LogRates u L) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => sectionSum u y n)
      (∑ k ∈ range n, convolution L u k * x^k) x := by
  unfold sectionSum
  simp_rw [sum_range_succ',pow_zero,mul_one]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum (u := range n)
    (A := fun k (y : ℝ) => u (k+1) * y^(k+1))
    (A' := fun k => convolution L u k * x^k) fun k _ => ?_)
  convert (hasDerivAt_pow (k+1) x).const_mul (u (k+1)) using 1
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,← h]
  ring

/-- The diagonals appearing in the derivative lie inside the rectangle of partial sums. -/
lemma triangle_le_rectangle (hu : ∀ n, 0 ≤ u n) (hl : ∀ n, 0 ≤ L n)
    (hx : 0 ≤ x) (n : ℕ) :
    (∑ k ∈ range n, convolution L u k * x^k) ≤
      (∑ j ∈ range n, L j * x^j) * sectionSum u x n := by
  let R := range n ×ˢ range (n+1)
  let w := fun p : ℕ × ℕ => (L p.1 * x^p.1) * (u p.2 * x^p.2)
  let deg := fun p : ℕ × ℕ => p.1+p.2
  have h : (∑ p ∈ R with deg p ∈ range n, w p) ≤ ∑ p ∈ R, w p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
      mul_nonneg (mul_nonneg (hl _) (pow_nonneg hx _)) (mul_nonneg (hu _) (pow_nonneg hx _))
  rw [← sum_fiberwise_eq_sum_filter] at h
  rw [sectionSum,sum_mul_sum,← sum_product']
  refine (le_of_eq ?_).trans h
  refine sum_congr rfl fun k hk => ?_
  have hd : R.filter (fun p => deg p = k) = antidiagonal k := by
    ext p
    simp only [R,mem_filter,mem_product,mem_range,deg,mem_antidiagonal] at *
    omega
  rw [hd,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,convolution,sum_mul]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  dsimp only [w]
  rw [show x^k = x^j * x^(k-j) by rw [← pow_add,Nat.add_sub_of_le hj']]
  ring

lemma partial_bound (h : LogRates u L) (h₀ : u 0 = 1)
    (hu : ∀ n, 0 ≤ u n) (hl : ∀ n, 0 ≤ L n) (hx : 0 ≤ x) (n : ℕ) :
    sectionSum u x n ≤ Real.exp (logPrefix L n x) := by
  let F := fun y => sectionSum u y n * Real.exp (-logPrefix L n y)
  have hd (y : ℝ) (hy : 0 ≤ y) : ∃ c ≤ (0:ℝ), HasDerivAt F c y := by
    refine ⟨_,?_,(section_deriv h n y).mul (logPrefix_deriv L n y).neg.exp⟩
    have h' := triangle_le_rectangle hu hl hy n
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right h' (Real.exp_pos (-logPrefix L n y)).le]
  have hm : AntitoneOn F (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · intro y hy
      obtain ⟨_,_,hc⟩ := hd y hy
      exact hc.continuousAt.continuousWithinAt
    · intro y hy
      obtain ⟨_,_,hc⟩ := hd y (interior_subset hy)
      exact hc.differentiableAt.differentiableWithinAt
    intro y hy
    obtain ⟨_,hc,he⟩ := hd y (interior_subset hy)
    exact he.deriv.le.trans hc
  have hzero : F 0 = 1 := by
    simp [F,sectionSum,logPrefix,sum_range_succ',h₀]
  have hle := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rw [hzero] at hle
  change sectionSum u x n * Real.exp (-logPrefix L n x) ≤ 1 at hle
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)] at hle
  exact hle

end
end MayerRatios.Strict
