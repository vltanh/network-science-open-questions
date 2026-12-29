module

public import ExcursionPoisson.Generators

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ExcursionPoisson



/-- The Stein differences bound the singleton and pair terms separately. See `thm:bound`. -/
theorem bound (s : Finset ℕ) (r : ℝ) (x : ℕ → ℝ) (f : Finset ℕ → ℝ)
    (hr : 0 ≤ r) (hx : ∀ i ∈ s, 0 ≤ x i)
    (h₁ : ∀ i ∈ s, |dropAt f i s| ≤ 1)
    (h₂ : ∀ i ∈ s, ∀ j ∈ s.erase i, |dropAt (dropAt f i) j s| ≤ 4/3) :
    |r * linear s x f + quadratic s x f / 2| ≤
      r * mass x s + (∑ i ∈ s, (x i)^2) / 2 +
      (2/3) * ∑ i ∈ s, ∑ j ∈ s.erase i, x i*x j := by
  have hlin : |linear s x f| ≤ mass x s := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro i hi
    rw [abs_mul, abs_of_nonneg (hx i hi)]
    exact mul_le_of_le_one_right (hx i hi) (h₁ i hi)
  have hquad : |quadratic s x f| ≤
      (∑ i ∈ s, (x i)^2) + (4/3) * ∑ i ∈ s, ∑ j ∈ s.erase i, x i*x j := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← add_sum_erase s _ hi]
    apply le_trans (abs_add_le _ _)
    apply add_le_add
    · have he : dropAt (dropAt f i) i s = dropAt f i s := by
        simp [dropAt]
      rw [he, abs_mul, abs_of_nonneg (mul_self_nonneg (x i)), pow_two]
      exact mul_le_of_le_one_right (mul_self_nonneg (x i)) (h₁ i hi)
    · apply le_trans (abs_sum_le_sum_abs _ _)
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hpos := mul_nonneg (hx i hi) (hx j (mem_erase.mp hj).2)
      rw [abs_mul, abs_of_nonneg hpos, mul_comm (4/3:ℝ)]
      exact mul_le_mul_of_nonneg_left (h₂ i hi j hj) hpos
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_of_nonneg hr, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_left hlin hr]

/-- The integrated bound has a quadratic primitive. See `lem:primitive`. -/
theorem palmChange (r a b x : ℝ) :
    HasDerivAt (change r a b) ((r+x)*a + b/2 + 2*a^2/3) x := by
  have hi := hasDerivAt_id' x
  have hd := (hi.mul_const (r*a + b/2 + 2*a^2/3)).add
    (((hi.mul hi).mul_const a).div_const 2)
  unfold change
  simp_rw [pow_two] at hd ⊢
  convert hd using 1
  ring

/-- Integrating the Palm shift bound uses only the first two moments. See `lem:cost`. -/
theorem steinCost (s : Finset ℕ) (r a b : ℝ) (m x : ℕ → ℝ)
    (ha : ∑ i ∈ s, m i * x i = a)
    (hb : ∑ i ∈ s, m i * (x i)^2 = b) :
    (∑ i ∈ s, m i * change r a b (x i)) = cost r a b := by
  have he (i : ℕ) : m i * change r a b (x i) =
      m i * x i * (r*a+b/2+2*a^2/3) + m i * (x i)^2 * (a/2) := by
    unfold change
    ring
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ha, hb]
  unfold cost
  ring

end ExcursionPoisson
