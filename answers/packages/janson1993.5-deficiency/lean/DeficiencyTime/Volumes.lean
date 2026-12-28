module

public import DeficiencyTime.Scaling

@[expose] public section
open Finset Function Filter Topology
open scoped Classical
noncomputable section

namespace DeficiencyTime


/-- The leading terms of iterated Euler derivatives give the length and volume moments. See `thm:moments`. -/
theorem moments (u : ℝ) (C : ℕ → ℕ → ℕ → ℝ) (μ : ℕ → ℝ)
    (hμ : Tendsto μ atTop (𝓝 0))
    (hc : ∀ a k, Tendsto (fun n => μ n ^ k * C n a k) atTop (𝓝 1)) (b a k : ℕ) :
    Tendsto (fun n => μ n ^ (k+2*b) * derivatives u (C n) b a k)
      atTop (𝓝 (∏ i ∈ range b, (u+k+2*i))) := by
  induction b generalizing a k with
  | zero => simpa [derivatives] using hc a k
  | succ b ih =>
    have h₁ := (hμ.mul (ih a (k+1))).const_mul (a:ℝ)
    have h₂ := (ih (a+1) (k+2)).const_mul (u+k)
    have he := h₁.add h₂
    simp only [zero_mul, mul_zero, zero_add] at he
    convert he using 1
    · ext n
      rw [derivatives]
      rw [show k+2*(b+1) = k+2+2*b by omega,
        show k+2+2*b = (k+1+2*b)+1 by omega, pow_succ]
      ring
    · rw [prod_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero]
      rw [mul_comm]
      congr 2
      refine prod_congr rfl fun i _ => ?_
      push_cast
      ring

/-- The second moment of an exchangeable sum from one and two coordinates. See `lem:average`. -/
theorem average {Ω I : Type} [Fintype Ω] [Fintype I] (p : Ω → ℝ)
    (y : Ω → I → ℝ) (a b : ℝ) (hd : ∀ i, ∑ h, p h * y h i * y h i = a)
    (ho : ∀ i j, i ≠ j → ∑ h, p h * y h i * y h j = b) :
    ∑ h, p h * (∑ i, y h i)^2 =
      (Fintype.card I:ℝ) * a + Fintype.card I * ((Fintype.card I:ℝ) - 1) * b := by
  have hs (i : I) :
      (∑ j, ∑ h, p h * y h i * y h j) = a + ((Fintype.card I:ℝ)-1)*b := by
    have he (j : I) :
        (∑ h, p h * y h i * y h j) = (if i = j then a-b else 0) + b := by
      by_cases h : i = j
      · subst j
        simp [hd]
      · simp [h, ho i j h]
    simp_rw [he]
    rw [sum_add_distrib]
    simp
    ring
  have he (h : Ω) : p h * (∑ i, y h i)^2 = ∑ i, ∑ j, p h * y h i * y h j := by
    rw [pow_two, ← mul_assoc, mul_sum _ _ (p h), sum_mul]
    simp_rw [mul_sum]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [show ∀ i, (∑ h, ∑ j, p h * y h i * y h j) =
       a + ((Fintype.card I:ℝ)-1)*b from fun i => by rw [sum_comm, hs]]
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

end DeficiencyTime
