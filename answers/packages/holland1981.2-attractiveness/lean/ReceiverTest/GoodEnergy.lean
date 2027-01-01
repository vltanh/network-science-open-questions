module

public import ReceiverTest.GoodDirection

@[expose] public section
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

namespace ReceiverTest
namespace Dense

namespace Concentration

open Score

variable {n : ℕ} {x : Fin n → ℝ} {b c C d : ℝ} {μ : Measure (Row n)}

def rowEffect (i : Fin n) : Effects n := (fun k => if k = i then 1 else 0, 0)

def colEffect (j : Fin n) : Effects n := (0, fun k => if k = j then 1 else 0)

def wholeEffect (n : ℕ) : Effects n := (fun _ => 1, 0)

def weightedEffect (x : Fin n → ℝ) : Effects n := (0,x)

private lemma curvature_upper (p q m u v : ℝ) (hm : 0 ≤ m) (hp : m ≤ p) (hq : m ≤ q) :
    p*u^2 + q*v^2 + 2*m*u*v - (p*u+q*v)^2 ≤ 2*p*u^2 + 2*q*v^2 := by
  linarith only [mul_nonneg hm (sq_nonneg (u-v)), sq_nonneg (p*u+q*v),
    mul_le_mul_of_nonneg_right hp (sq_nonneg u), mul_le_mul_of_nonneg_right hq (sq_nonneg v)]

lemma row_dot (Z : Grid n) (i : Fin n) : dot Z (rowEffect i) = ∑ j, Z i j := by
  simp [dot, sh, rowEffect, mul_ite]

lemma col_dot (Z : Grid n) (j : Fin n) : dot Z (colEffect j) = inSum Z j := by
  simp [dot, sh, colEffect, mul_ite, inSum]

lemma whole_dot (Z : Grid n) : dot Z (wholeEffect n) = total Z := by
  simp [dot, sh, wholeEffect, total]

lemma weighted_dot (Z : Grid n) (x : Fin n → ℝ) :
    dot Z (weightedEffect x) = ∑ j, x j * inSum Z j := by
  unfold dot
  rw [sum_comm]
  simp only [weightedEffect, sh, Pi.zero_apply, zero_add, inSum, mul_sum, mul_comm]

namespace Setting

variable (H : Setting x b c C d μ)
include H

lemma factor_pos : 0 < factor C := by
  have hC := H.Cpos
  unfold factor
  positivity

lemma odds_upper (i : Fin n) : x i ≤ C^2 := by
  apply (H.params.2.2.2.2.2.2 i).2.trans
  rw [sq]
  exact mul_le_mul_of_nonneg_left H.params.2.2.2.1 H.Cpos.le

lemma odds_lower (i : Fin n) : c*d ≤ n*x i := by
  have h := mul_le_mul_of_nonneg_left (H.params.2.2.2.2.2.2 i).1 H.npos.le
  rw [mul_left_comm, H.nq] at h
  exact h

lemma arc_upper (i j : Fin n) : 2 * arcProb (x i) (x j) b ≤ factor C * x i := by
  have hb := H.params.bpos
  have hi := H.params.pos i
  have hj := H.params.pos j
  have he : b*x j ≤ C^3 := by
    rw [pow_succ', sq]
    exact mul_le_mul H.params.2.2.2.2.2.1 (by simpa [sq] using H.odds_upper j) hj.le H.Cpos.le
  have hden : 1 ≤ 1+x i+x j+b*x i*x j := by
    linarith only [hi,hj,show 0 < b*x i*x j by positivity]
  unfold arcProb factor
  rw [mul_right_comm 2 _ (x i), mul_assoc 2 (x i)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply (div_le_self (by positivity) hden).trans
  exact mul_le_mul_of_nonneg_left (add_le_add_right he _) hi.le

lemma dot_eq (A : Digraph n) (w : Effects n) :
    ⟪eta x b A,design x b w⟫ = dot (centeredArc x b A) w := by
  rw [eta_inner_design H.params]
  unfold dot off
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i = j <;> simp [sh, centeredArc, hij]

lemma design_upper (w : Effects n) :
    ‖design x b w‖^2 ≤ factor C * ∑ i, ∑ j, x i * (sh w i j)^2 := by
  let g (i j : Fin n) := 2*arcProb (x i) (x j) b * (sh w i j)^2
  rw [norm_design_sum H.params]
  apply le_trans (b := off g)
  · rw [← pair_sum]
    refine sum_le_sum fun e _ => ?_
    have h₁ := H.params.weight_pos e (true,false)
    have h₂ := H.params.weight_pos e (false,true)
    have hp := (le_add_of_nonneg_right h₁.le).trans_eq (weight_first x b e)
    have hq := (le_add_of_nonneg_right h₂.le).trans_eq (weight_second x b e)
    rw [(value_moments H.params w e).2]
    exact curvature_upper _ _ _ _ _ (H.params.weight_pos e (true,true)).le hp hq
  · rw [off, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    split
    · exact mul_nonneg H.factor_pos.le (mul_nonneg (H.params.pos i).le (sq_nonneg _))
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (H.arc_upper i j) (sq_nonneg _)

lemma row_norm (i : Fin n) :
    ‖design x b (rowEffect i)‖^2 ≤ factor C * (n*x i) := by
  apply (H.design_upper _).trans_eq
  simp [sh, rowEffect, ite_pow, mul_ite]

lemma col_norm (j : Fin n) :
    ‖design x b (colEffect j)‖^2 ≤ factor C * d := by
  apply (H.design_upper _).trans_eq
  simp [sh, colEffect, ite_pow, mul_ite, H.degree]

lemma whole_norm :
    ‖design x b (wholeEffect n)‖^2 ≤ factor C * (n*d) := by
  apply (H.design_upper _).trans_eq
  simp [sh, wholeEffect, ← mul_sum, H.degree]

lemma weighted_norm :
    ‖design x b (weightedEffect x)‖^2 ≤ (factor C * C^2) * d^2 := by
  apply (H.design_upper _).trans
  calc
    _ = factor C * (d * ∑ j, (x j)^2) := by
      simp only [sh, weightedEffect, Pi.zero_apply, zero_add, ← mul_sum, ← sum_mul, H.degree]
    _ ≤ factor C * (d * (C^2*d)) := by
      have h := sum_le_sum (s := univ) (fun j _ =>
        mul_le_mul_of_nonneg_right (H.odds_upper j) (H.params.pos j).le)
      rw [← mul_sum, H.degree] at h
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by simpa [sq] using h)
        H.dpos.le) H.factor_pos.le
    _ = _ := by ring

end Setting

end Concentration
end Dense
end ReceiverTest
