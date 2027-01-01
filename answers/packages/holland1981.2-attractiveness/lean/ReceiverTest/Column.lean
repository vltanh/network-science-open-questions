module

public import ReceiverTest.Profile

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ReceiverTest

variable {V : Type} [Fintype V]

/-- Poisson gain for uniform columns including empty margins. See `thm:fit`. -/
theorem equalityGain {V : Type} [Fintype V] (d m : ℝ) (v : V → ℝ)
    (hd : 0 < d) (hm : 0 < m) (hv : ∑ j, v j = Fintype.card V*m)
    (hn : 0 < Fintype.card V) :
    (∑ j, D d (v j)) - D (Fintype.card V*d) (∑ j, v j) = ∑ j, D m (v j) := by
  have hn' : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have h (y : ℝ) : D d y - D m y = 2*(y*Real.log (m/d)+d-m) := by
    unfold D
    by_cases hy : y = 0
    · rw [hy]
      ring
    rw [Real.log_div hy hd.ne', Real.log_div hy hm.ne', Real.log_div hm.ne' hd.ne']
    ring
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add, ← sum_sub_distrib]
  simp_rw [h]
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← sum_mul, hv, sum_const, sum_const,
    card_univ, nsmul_eq_mul, nsmul_eq_mul]
  unfold D
  rw [mul_div_mul_left _ _ hn']
  ring

/-- Weighted quadratic projection on the centered columns. See `lem:quadratic`. -/
theorem quadratic {V : Type} [Fintype V] (z : V → ℝ) (d : ℝ)
    (hn : 0 < Fintype.card V) :
    let n : ℝ := Fintype.card V
    let t := ∑ i, z i
    (∑ i, (z i - t/n)^2 / d) = (∑ i, (z i)^2 / d) - t^2/(n*d) := by
  have hn' : (Fintype.card V : ℝ) ≠ 0 := by positivity
  dsimp
  simp only [div_eq_mul_inv, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_univ, nsmul_eq_mul]
  by_cases hd : d = 0
  · simp [hd]
  field_simp
  ring

/-- Difference between deviance and the score statistic. See `lem:quadratic`. -/
theorem residual {V : Type} [Fintype V] (d : ℝ) (z : V → ℝ) :
    let n : ℝ := Fintype.card V
    let t := ∑ i, z i
    spread d z - ((∑ j, (z j)^2 / d) - t^2/(n*d)) =
      (∑ j, rem d (z j)) - rem (n*d) t := by
  dsimp [rem,spread]
  rw [sum_sub_distrib]
  ring

end ReceiverTest
