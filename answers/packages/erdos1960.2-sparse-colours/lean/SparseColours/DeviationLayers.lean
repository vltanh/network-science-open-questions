module

public import SparseColours.DeviationWeight

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Deviation

open SparseColours.Occ
open Real (exp)

variable {V : Type} [Fintype V] {n m u q k d : ℕ}

private lemma slack_ratio : exp (2 + 1/16) / 8 ≤ 99/100 := by
  have h : exp 1 ≤ 2719/1000 := by linarith only [Real.exp_one_lt_d9]
  have h₂ : exp (1/16) ≤ 16/15 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/16)
      (by norm_num)).trans ?_
    norm_num
  rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add,Real.exp_add,← sq]
  linarith only [mul_le_mul (pow_le_pow_left₀ (Real.exp_pos _).le h 2) h₂
    (Real.exp_pos _).le (by norm_num)]

private lemma layers (hn : 0 < n) (k u : ℕ) :
    (n.choose k:ℝ) * (price n u k * exp k) ≤ u * (99/100)^k := by
  have h₁ : (n.choose k:ℝ) * ((k:ℝ)/n)^k ≤ exp k := by
    refine (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k n)
      (by positivity : 0 ≤ ((k:ℝ)/n)^k)).trans ?_
    rw [div_mul_eq_mul_div,← mul_pow,mul_div_cancel₀ _ (by positivity)]
    exact Real.pow_div_factorial_le_exp _ (by positivity) _
  calc
    _ = u * ((n.choose k:ℝ) * ((k:ℝ)/n)^k * exp k * exp ((k:ℝ)/16) / 8^k) := by
      rw [price,stepSize,show (k:ℝ)/(8*n) = k/n/8 by ring,div_pow _ 8]
      ring
    _ ≤ u * (exp k * exp k * exp ((k:ℝ)/16) / 8^k) := by gcongr
    _ = u * (exp (2 + 1/16) / 8)^k := by
      rw [div_pow (exp _),← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add]
      congr 3
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) slack_ratio k) (by positivity)

lemma total_price (hn : 2 ≤ Fintype.card V) (u : ℕ) :
    ∑ S : Finset V, price (Fintype.card V) u S.card * exp (S.card:ℝ) ≤ 100*u := by
  let n := Fintype.card V
  have hh := sum_powerset_apply_card (x:=univ (α:=V)) (fun k => price n u k * exp (k:ℝ))
  simp only [powerset_univ,card_univ,nsmul_eq_mul] at hh
  rw [hh]
  refine (sum_le_sum fun k _ => layers (by omega : 0 < Fintype.card V) k u).trans ?_
  rw [← mul_sum, mul_comm 100]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [geom_sum_eq (by norm_num : (99:ℝ)/100 ≠ 1),div_le_iff_of_neg (by norm_num)]
  linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 99/100) (Fintype.card V+1)]

end SparseColours.Deviation
