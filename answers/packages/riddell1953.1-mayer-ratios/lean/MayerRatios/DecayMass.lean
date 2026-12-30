module

public import MayerRatios.Boundary

@[expose] public section

namespace MayerRatios.Decay

open Finset
open scoped Classical
noncomputable section

private lemma scale_bound {r x a m : ℝ} (hm : 0 < m)
    (hx : x = r * (1 - 1/(2*m))) (hx' : x < r)
    (h : (r-x)*(5*r-3*x)*a^2 ≤ 4) : r*a ≤ 2 * Real.sqrt m := by
  have h₁ : (r-x)*(2*r)*a^2 ≤ 4 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith : 2*r ≤ 5*r-3*x) (sub_nonneg.mpr hx'.le)) (sq_nonneg _)) h
  have h₂ : m * ((r-x)*(2*r)*a^2) = (r*a)^2 := by
    rw [hx]
    field_simp
    ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [← h₂, mul_pow, Real.sq_sqrt hm.le]
  linarith only [mul_le_mul_of_nonneg_left h₁ hm.le]

/-- With this radial truncation each of the first m terms retains at least half its mass. -/
private lemma bernoulli {m : ℝ} (hm : 1 ≤ m) {j : ℕ} (hj : (j:ℝ) ≤ m) :
    (1:ℝ) ≤ 2 * (1 - 1/(2*m))^j := by
  have hm' : 0 < m := zero_lt_one.trans_le hm
  have hu : 1/(2*m) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := one_add_mul_le_pow (by linarith : -2 ≤ -(1/(2*m))) j
  rw [← sub_eq_add_neg] at h
  have ht := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 1/(2*m))
  have he : m * (1/(2*m)) = 1/2 := by field_simp
  linarith only [h,ht,he]

lemma origin {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f) (m : ℕ) :
    ∑ j ∈ range m, rooted f j / growth f ^ j ≤ 4 * growth f * Real.sqrt m := by
  by_cases hz : m = 0
  · simp [hz]
  have hm : (1:ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  have hp : 0 < (m:ℝ) := zero_lt_one.trans_le hm
  have hg : 0 < growth f := Real.exp_pos _
  let r := (growth f)⁻¹
  have hr : 0 < r := inv_pos.mpr hg
  let s := 1 - 1/(2*(m:ℝ))
  have hs : 0 ≤ s := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hx : 0 ≤ r * s := mul_nonneg hr.le hs
  have hx' : r*s < r := mul_lt_of_lt_one_right hr (sub_lt_self _ (by positivity))
  obtain ⟨hseries,_,hbound⟩ := uniformEdge hd hf _ hx hx'
  have hu := (growthBounds hd hf).2.2.1
  have h₁ : ∑ j ∈ range m, rooted f j / growth f ^ j ≤
      2 * stepSeries (rooted f) (r*s) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (hseries.sum_le_tsum (range m) fun n _ =>
        mul_nonneg (zero_le_one.trans (hu n).1) (pow_nonneg hx _)) (by norm_num))
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have hj' : (j:ℝ) ≤ m := by exact_mod_cast (mem_range.mp hj).le
    have h : 1 ≤ 2*s^j := bernoulli hm hj'
    rw [div_eq_mul_inv,← inv_pow, mul_pow]
    change rooted f j * r^j ≤ _
    linarith only [mul_le_mul_of_nonneg_left h
      (mul_nonneg (zero_le_one.trans (hu j).1) (pow_nonneg hr.le j))]
  have h₂ := scale_bound hp rfl hx' hbound
  refine h₁.trans ?_
  have h₄ := mul_le_mul_of_nonneg_left h₂ hg.le
  rw [← mul_assoc,show growth f * r = 1 from mul_inv_cancel₀ hg.ne',one_mul] at h₄
  linarith only [h₄]

end
end MayerRatios.Decay

namespace MayerRatios

/-- An interval of density coefficients has at most square-root mass. -/
theorem localMass {d : ℕ} (hd : 0 < d) {f : Space d → ℝ} (hf : Repulsive f)
    (k m : ℕ) :
    ∑ j ∈ Finset.range m, rooted f (k+j) / growth f ^ (k+j) ≤
      20 * Real.sqrt m := by
  have hg : growth f ≤ 3 := by
    refine (growthBounds hd hf).2.1.trans ?_
    have h := Real.abs_exp_sub_one_le (show |(1:ℝ)| ≤ 1 by simp)
    rw [abs_one] at h
    linarith [(abs_le.mp h).2]
  refine ((renewalIntervals hd hf k m).trans (Decay.origin hd hf m)).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg m)

end MayerRatios
