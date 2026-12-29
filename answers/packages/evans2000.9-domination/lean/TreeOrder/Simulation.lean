module

public import TreeOrder.Hinge

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace TreeOrder

variable {V : Type}

set_option maxHeartbeats 700000 in
private lemma route (x y w B G : ℝ) (hy : x^2 < y) (hw : y ≤ w)
    (ht : w < 1) (hs : y ≤ w^2)
    (hB : 0 ≤ B) (hG : 0 ≤ G) (hBG : B + G = 4*(1-w))
    (h₂ : 2*(w-y) + B ≤ 3*(1-y)) (h₃ : G ≤ 1-y)
    (hcost : B*(1+x^2)*(1-y) + G*(1+3*y-x^2*(3+y)) ≤ 4*(1-w^2)*(1-y)) :
    Forward x y w := by
  let p := 2*(w-y)/(3*(1-y))
  let q := B/(3*(1-y))
  let r := G/(1-y)
  have hd : 0 < 1-y := by linarith
  have hx : 0 < 1-x^2 := by linarith
  have hpy : 0 < y := by nlinarith
  have ha : 0 < 1+3*y-x^2*(3+y) := by
    linarith only [mul_pos (sub_pos.mpr hy) (show 0 < 3+y by linarith),
      mul_pos hd (show 0 < 1+y by linarith)]
  have hp : 0 ≤ p := by
    have := sub_nonneg.mpr hw
    unfold p
    positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hpq : p+q ≤ 1 := by
    unfold p q
    rw [← add_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hr' : r ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  let R : Fin 4 → Fin 3 → ℝ := ![![1,0,0],![p,q,0],![0,r,0],![0,0,0]]
  apply filling _ _ _ _ R
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [R, hp, hq, hr]
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_three, R, hpq, hr']
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_four, R, massA, massB]
    · unfold p
      field_simp
      linarith only [mul_nonneg hx.le (sub_nonneg.mpr hs), mul_nonneg (sq_nonneg x) (sq_nonneg (1-w))]
    · unfold q r
      field_simp
      linarith only [hcost]
    · linarith only [sq_nonneg (1-w), hy, hw]
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_four, R, biasA, biasB]
    · unfold p
      field_simp
      ring
    · unfold q r
      field_simp
      linarith only [congrArg (fun z : ℝ => x*z) hBG]
  · simp [Fin.sum_univ_four, Fin.sum_univ_three, massA, massB]
    ring
  · simp [Fin.sum_univ_four, Fin.sum_univ_three, R, massA]
    have := sub_nonneg.mpr hpq
    have := sub_nonneg.mpr hr'
    positivity

/-- Route agreement, mixed and dissenting observations. See `thm:channel`. -/
theorem simulation (x y w : ℝ) (hx : 0 < x) (hy : x^2 < y) (hw : y ≤ w)
    (ht : w < 1) (hs : y ≤ w^2) : Forward x y w := by
  by_cases hk : 0 ≤ 1+y-2*w
  · apply route x y w (3-2*w-y) (1+y-2*w) hy hw ht hs (by linarith) hk
      (by ring) (by linarith) (by linarith)
    have hw' : 0 ≤ w := (sq_pos_of_pos hx).le.trans (hy.le.trans hw)
    have hm : 0 ≤ w*(1+y)-2*y := by
      linarith only [mul_nonneg hw' (sq_nonneg (1-w)),
        mul_nonneg (show 0 ≤ 2-w by linarith) (sub_nonneg.mpr hs)]
    linarith only [mul_nonneg (sub_nonneg.mpr hy.le) hm,
      mul_nonneg (mul_nonneg (show 0 ≤ 1-y by linarith) (sub_nonneg.mpr hw))
        (sub_nonneg.mpr ht.le)]
  · apply route x y w (4*(1-w)) 0 hy hw ht hs (by linarith) le_rfl
      (by ring) (by linarith) (by linarith)
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.le) (show 0 ≤ w-x^2 by linarith))
      (show 0 ≤ 1-y by linarith)]

end TreeOrder
