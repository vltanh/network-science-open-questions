module

public import LateClique.Medium
public import LateClique.Macro
public import LateClique.ComponentLaw

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {d k n m j i : ℕ} {η : ℝ}
    {S T : Finset (Fin n)} {G : Graph (Fin n)}
variable {C K B x : ℝ}
open Filter Topology

lemma logPower_over_n (m : ℕ) :
    Tendsto (fun n : ℕ => log n^m * (1/(n:ℝ))) atTop (𝓝 0) := by
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp log_nat_large
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp [Real.exp_neg,Real.exp_log (by positivity : 0 < (n:ℝ))]

lemma logPower_exp {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Tendsto (fun n : ℕ => log n^m * exp (-c*n)) atTop (𝓝 0) := by
  have ht := (logPower_over_n m).div_const c
  rw [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact .of_forall fun n => mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _) (Real.exp_pos _).le
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [neg_mul,Real.exp_neg,← one_div,mul_div_assoc,div_div]
  have hh : (n:ℝ)*c ≤ exp (c*n) := by linarith [Real.add_one_le_exp (c*n)]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hh)
    (pow_nonneg (Real.log_natCast_nonneg _) _)

lemma logPower_ratio (B : ℝ) (k : ℕ) (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => log n^(k*(d-1)) * (B/(log n)^(d-1))^(k+1)) atTop (𝓝 0) := by
  have ht := ((tendsto_pow_atTop (by omega : d-1 ≠ 0)).comp log_nat_large).const_div_atTop
    (B^(k+1))
  refine ht.congr' ?_
  filter_upwards [log_nat_large.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  rw [Nat.mul_comm k,pow_mul,pow_succ,pow_succ,div_pow]
  field_simp

lemma cut_remainder_limit (hd : 3 ≤ d) (k : ℕ) :
    ∃ η : ℝ, 0 < η ∧ Tendsto (fun n : ℕ =>
      (log n)^(k*(d-1)) * finalMean (V:=Fin n) d (remainder k η)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := cutBound d hd
  let K := 2*C*exp 1
  let B := 2*K*4^(d-1)
  obtain ⟨η,hη,hm⟩ := rate_parameters hC (K:=K) (by unfold K; positivity)
  obtain ⟨c,hc,hmacro⟩ := macroscopic d hd η hη
  let m := k*(d-1)
  refine ⟨η,hη,?_⟩
  have hd' : 2 ≤ d := by omega
  have ht := (logPower_exp hc m).add (((logPower_ratio B k hd').add
    (logPower_over_n m)).const_mul 2)
  rw [add_zero,mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact .of_forall fun n => mul_nonneg (pow_nonneg (Real.log_natCast_nonneg _) _)
      (final_nonneg d _ (cutRemainder_nonneg _ _))
  filter_upwards [eventually_ge_atTop (9:ℕ),log_nat_large.eventually_gt_atTop 0,
    ((tendsto_pow_atTop (by omega : d-1 ≠ 0)).comp log_nat_large).eventually_ge_atTop B,
    hmacro] with n hn hl hN hma
  refine (mul_le_mul_of_nonneg_left
    (cutRemainder_bound hd' (C:=C) h hC (K:=K) rfl (B:=B) rfl hn hl hN hm hma k)
    (pow_nonneg hl.le m)).trans (le_of_eq ?_)
  unfold m
  ring

lemma factorial_quotient (k : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial k:ℝ) / (n:ℝ)^k) atTop (𝓝 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := (((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop k).const_sub 1).mul ih
    rw [sub_zero,one_mul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hn.le,pow_succ]
    have hp : 0 < n := by omega
    field_simp

lemma choose_limit (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k:ℝ)/(n:ℝ)^k) atTop (𝓝 (1/(k.factorial:ℝ))) := by
  have h := (factorial_quotient k).div_const (k.factorial:ℝ)
  refine h.congr' (.of_forall ?_)
  intro n
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have hk : (k.factorial:ℝ) ≠ 0 := by positivity
  rw [mul_div_assoc,mul_div_cancel_left₀ _ hk]

end LateClique
