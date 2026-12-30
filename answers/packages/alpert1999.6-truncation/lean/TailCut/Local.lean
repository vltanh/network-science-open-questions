module

public import TailCut.Extremes

@[expose] public section
open Finset

open scoped Classical
noncomputable section

namespace TailCut


/-- The path response is close in absolute sum to its leading term. See `lem:path`. -/
theorem pathError {I : Type} [Fintype I] (R : I → I → ℝ) (w e : I → ℝ)
    (l : ℝ) (hl : 4 < l) (he : ∑ i, |e i| = 1)
    (hr : ∀ j, ∑ i, |R i j| ≤ 4)
    (hw : ∀ i, l*w i = (∑ j, R i j*w j) - e i) :
    ∑ i, |w i + e i/l| ≤ 4/(l*(l-4)) := by
  have hp : 0 < l := by linarith
  let a := fun i => ∑ j, R i j*w j
  have ha : ∑ i, |a i| ≤ 4 * ∑ j, |w j| := by
    refine le_trans (sum_le_sum (fun i _ => abs_sum_le_sum_abs (fun j => R i j*w j) univ)) ?_
    simp_rw [abs_mul]
    rw [sum_comm,Finset.mul_sum]
    apply sum_le_sum
    intro j _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr j) (abs_nonneg _)
  have hw' : l * ∑ i, |w i| ≤ (∑ i, |a i|) + (∑ i, |e i|) := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← abs_of_pos hp, ← abs_mul, hw]
    exact abs_sub _ _
  have id : l * ∑ i, |w i + e i/l| = ∑ i, |a i| := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    have h : l*(w i + e i/l) = a i := by
      rw [mul_add, hw, mul_div_cancel₀ _ hp.ne']
      exact sub_add_cancel _ _
    calc
      _ = |l*(w i + e i/l)| := by rw [abs_mul,abs_of_pos hp]
      _ = _ := by rw [h]
  apply (le_div_iff₀ (mul_pos hp (sub_pos.mpr hl))).mpr
  linarith only [congrArg (fun z : ℝ => z*(l-4)) id, ha, hw', he,
    mul_le_mul_of_nonneg_right ha (sub_pos.mpr hl).le]

/-- The tree spectrum gives uniform bounds on the correction parameters. See `lem:parameters`. -/
theorem parameters (q l H N : ℝ) (hq : 100000 ≤ q)
    (hl : q+7/4 ≤ l) (hu : l ≤ q+6)
    (hH : 400*q^3+1 ≤ H) (hb : H ≤ 1200*q^3)
    (hn : 1 ≤ N) (hN : N ≤ 4) :
    1/(2*q) ≤ 1/(l-1) ∧ 1/(l-1) ≤ 1/(q+3/4) ∧
    80*q^3 ≤ (H-l)/N ∧ (H-l)/N ≤ 1200*q^3 := by
  have qp : 0 < q := by linarith
  have np : 0 < N := by linarith
  have lp : 0 < l-1 := by linarith
  have qq : q ≤ q^3 := by
    nlinarith [mul_nonneg qp.le (show 0 ≤ q^2-1 by nlinarith)]
  refine ⟨?_,?_,(le_div_iff₀ np).mpr ?_,(div_le_iff₀ np).mpr ?_⟩
  · exact one_div_le_one_div_of_le lp (by linarith)
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · nlinarith [mul_le_mul_of_nonneg_left hN (show 0 ≤ q^3 by positivity)]
  · nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ q^3 by positivity)]

end TailCut
