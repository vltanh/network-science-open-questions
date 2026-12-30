module

public import SparseColours.VectorCore
public import SparseColours.Crossing
public import Mathlib.Data.Nat.Choose.Bounds

/-! Summing the probabilities of dense vertex sets before a small linear time. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace SparseColours.VectorLaw
open Occ

variable {V : Type} [Fintype V] {m n k : ℕ}

private theorem exp_upper (k : ℕ) : Real.exp k ≤ (4 : ℝ)^k := by
  have ht : Real.exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg,← one_div] at h
    have hu : 1/2 ≤ 1/Real.exp (1/2) := by linarith only [h]
    linarith only [(le_div_iff₀ (Real.exp_pos _)).mp hu]
  have h : Real.exp 1 ≤ 4 := by
    rw [show (1 : ℝ) = 1/2+1/2 by norm_num,Real.exp_add]
    nlinarith only [ht,Real.exp_pos (1/2)]
  rw [← mul_one (k:ℝ),Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h k

private theorem choose_bound (hn : 0 < n) (k : ℕ) :
    (n.choose k : ℝ) * ((k:ℝ)/n)^k ≤ 4^k := by
  refine (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k n) (by positivity)).trans ?_
  refine le_trans ?_ ((Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k).trans (exp_upper k))
  rw [div_mul_eq_mul_div,← mul_pow,mul_div_cancel₀ _ (by positivity)]

private theorem scaled_excess (hn : 0 < n) (k : ℕ) :
    (n.choose k : ℝ) * (Real.exp k * ((k:ℝ)/(128*n))^(k+2)) ≤ (1/2)^k/(n:ℝ)^2 := by
  have hk : (k:ℝ)^2 ≤ 4^k := by
    have hh : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
    refine (pow_le_pow_left₀ (by positivity) hh 2).trans_eq ?_
    rw [pow_right_comm]
    norm_num
  calc
    _ = ((n.choose k : ℝ) * ((k:ℝ)/n)^k * Real.exp k * (k:ℝ)^2) /
          128^k / (n:ℝ)^2 / 128^2 := by
      rw [pow_add,show (k:ℝ)/(128*n) = k/n/128 by ring,div_pow (k/n:ℝ) 128 k]
      ring
    _ ≤ ((4:ℝ)^k * 4^k * 4^k) / 128^k / (n:ℝ)^2 / 128^2 := by
      have h := mul_le_mul (choose_bound hn k) (exp_upper k) (Real.exp_pos _).le (by positivity)
      have h' := mul_le_mul h hk (by positivity) (by positivity)
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right h' (by positivity)) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← mul_pow,← mul_pow,← div_pow,show (4:ℝ)*4*4/128 = 1/2 by norm_num]
      exact div_le_self (by positivity) (by norm_num)

private theorem layer_bound (hn : 2 ≤ Fintype.card V) (hm : 128*m ≤ Fintype.card V)
    (hk : 4 ≤ k) :
    (∑ S ∈ univ.powersetCard k, draws (excess (V:=V) S) m 0) ≤
      (1/2)^k/(Fintype.card V : ℝ)^2 := by
  let g (i : ℕ) := Real.exp i * ((i:ℝ)/(128*Fintype.card V))^(i+2)
  have he (S : Finset V) (hs : S ∈ univ.powersetCard k) :
      draws (excess S) m 0 ≤ g S.card :=
    excess_bound hn hm S ((mem_powersetCard.mp hs).2.symm ▸ hk)
  refine (sum_le_sum he).trans ?_
  rw [sum_powersetCard,card_univ,nsmul_eq_mul]
  exact scaled_excess (by omega) k

theorem early_iid (hn : 2 ≤ Fintype.card V) (hm : 128*m ≤ Fintype.card V) :
    draws (fun x : Graph V => 1-feasible 3 0 x) m 0 ≤ 2/(Fintype.card V:ℝ)^2 := by
  refine (draws_le union_bound m 0).trans ?_
  simp only [draws_sum]
  refine (sum_le_sum (fun k hk => layer_bound hn hm (mem_Icc.mp hk).1)).trans ?_
  simp only [div_eq_mul_inv,← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hs : Icc 4 (Fintype.card V) ⊆ range (Fintype.card V+1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  simp only [← div_eq_mul_inv]
  rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1),div_le_iff_of_neg (by norm_num)]
  linarith only [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (Fintype.card V+1)]

theorem early_simple (hn : 2 ≤ Fintype.card V) (hm : 128*m ≤ Fintype.card V)
    (hL : m ≤ lengthAll V) :
    failureProb V 3 0 m ≤ penalty 1 * 2/(Fintype.card V:ℝ)^2 := by
  have h := fresh_avg hn (Γ:=1) (by omega) hL
    (f:=fun ω => 1-feasible 3 0 (lastGraph 0 ω))
    (fun _ => by unfold feasible; split <;> norm_num)
  have : Nonempty (Fresh V m) := Fintype.card_pos_iff.mp (fresh_pos hL)
  rw [avg_sub,avg_const,last_avg (fun x => 1-feasible 3 0 x)] at h
  rw [failure_formula 3 0 hL,mul_div_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (early_iid hn hm) (Real.exp_pos _).le)

theorem late_simple {q R : ℕ} [NeZero q] (hn : 2*q ≤ Fintype.card V)
    (hL : horizon q R * Fintype.card V ≤ lengthAll V) :
    1 - failureProb V q (R*Fintype.card V) (horizon q R*Fintype.card V) ≤
      penalty (horizon q R) * Real.exp (-(Fintype.card V:ℝ)) := by
  have hn' : 2 ≤ Fintype.card V := by have := NeZero.pos q; omega
  have h := fresh_avg hn' le_rfl hL
    (f:=fun ω => feasible q (R*Fintype.card V) (lastGraph 0 ω))
    (fun _ => feasible_nonneg _ _ _)
  rw [last_avg] at h
  rw [failure_formula q _ hL,sub_sub_cancel]
  exact h.trans (mul_le_mul_of_nonneg_left (improbable q hn le_rfl) (Real.exp_pos _).le)

theorem exp_quadratic {c : ℝ} (hc : 0 < c) (hn : 0 < n) :
    Real.exp (-(c*n)) ≤ 2/c^2/(n:ℝ)^2 := by
  have h := Real.pow_div_factorial_le_exp (c*n) (by positivity) 2
  norm_num [Nat.factorial] at h
  rw [Real.exp_neg]
  refine (inv_anti₀ (by positivity) h).trans_eq ?_
  rw [inv_div,mul_pow]
  ring

end SparseColours.VectorLaw
