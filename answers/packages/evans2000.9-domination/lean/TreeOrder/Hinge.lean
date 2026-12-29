module

public import TreeOrder.Channel

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeOrder

variable {V : Type}

private lemma bounds (x y : ℝ) (h : x^2 < y) (hy : y < 1) :
    0 < 1+3*y-x^2*(3+y) ∧ 0 < (1+y)^2-4*x^2 := by
  have h₀ := mul_pos (sub_pos.mpr h) (show 0 < 3+y by nlinarith)
  have h₁ := mul_pos (sub_pos.mpr hy) (show 0 < 1+y by nlinarith)
  constructor <;> nlinarith

/-- A test for the all-agreement row of the paired experiment. See `lem:necessary`. -/
theorem necessary (x y w : ℝ) (hx : 0 < x) (hy : x^2 < y) (hw : y ≤ w)
    (ht : w < 1) (h : Forward x y w) :
    0 ≤ w^2 - y + x^2*(1 + y - 2*w) := by
  have hp : 0 < y := by nlinarith
  have ha := (bounds x y hy (hw.trans_lt ht)).1
  have hb : 0 < 1-y := by linarith
  have hc : 0 < 1-x^2 := by linarith
  have aux := testing _ _ _ _ (1+x^2) (2*x) ![1,0,0]
    ![2*x*(1-y)*(1-x^2),0,0,0] h
  have test := aux (by intro j; fin_cases j <;> norm_num)
    (by intro i; fin_cases i <;> simp; positivity)
    (by
      intro i
      fin_cases i <;> simp [massA, biasA] <;>
        linarith only [mul_pos hx (sub_pos.mpr hy), mul_pos hx (mul_pos hb hc)])
    (by
      intro i
      apply sub_nonpos.mpr
      rw [neg_mul]
      exact le_trans (neg_nonpos.mpr (by fin_cases i <;> simp [biasA] <;> positivity))
        (by fin_cases i <;> simp [massA] <;> positivity))
  simp [Fin.sum_univ_three, Fin.sum_univ_four, massB, biasB] at test
  apply nonneg_of_mul_nonneg_right _ hx
  linarith only [test]

/-- A common obstruction in the reverse direction. See `thm:reverse`. -/
theorem reverseImpossible (x y w : ℝ) (hx : 0 < x) (hy : x^2 < y) (hw : y ≤ w)
    (ht : w < 1) : ¬ Reverse x y w := by
  intro h
  have hp : 0 < y := by nlinarith
  have hp' := hp.trans_le hw
  have ha := (bounds x w (hy.trans_le hw) ht).2
  have hb : 0 < 1-w := by linarith
  have hc : 0 < 1-w^2 := by nlinarith
  have hm : 0 < (1+w)^2-4*x^2+2*(1-w)^2 := by positivity
  have aux := testing _ _ _ _ (1+y) (2*x) ![1,1,0,0]
    ![2*x*((1+y)^2-4*x^2),0,0] h
  have test := aux (by intro j; fin_cases j <;> norm_num)
    (by intro i; have := (bounds x y hy (hw.trans_lt ht)).2; fin_cases i <;> simp; positivity)
    (by
      intro i
      fin_cases i <;> simp [massB, biasB] <;>
        linarith only [mul_nonneg hx.le (sq_nonneg (w-y)),
          mul_nonneg (mul_pos hx hb).le (sub_nonneg.mpr hw), mul_pos hx hm])
    (by
      intro i
      apply sub_nonpos.mpr
      rw [neg_mul]
      exact le_trans (neg_nonpos.mpr (by fin_cases i <;> simp [biasB] <;> positivity))
        (by fin_cases i <;> simp [massB] <;> positivity))
  simp [Fin.sum_univ_three, Fin.sum_univ_four, massA, biasA] at test
  linarith only [test, mul_pos (mul_pos hx (sub_pos.mpr (hw.trans_lt ht))) (sub_pos.mpr hy)]

end TreeOrder
