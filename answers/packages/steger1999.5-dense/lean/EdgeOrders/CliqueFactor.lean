module

public import EdgeOrders.Prefix
public import EdgeOrders.Factorial

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace EdgeOrders

theorem factorial_log_sum (a b : ℕ) (h : a ≤ b) :
    ∑ i ∈ Ioc a b, Real.log (i:ℝ) =
      Real.log (b.factorial:ℝ) - Real.log (a.factorial:ℝ) := by
  induction b,h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ioc_succ_top h, ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring

private theorem factorial_tangent (a b : ℕ) (ha : 1 ≤ a) (h : a ≤ b) :
    b * Real.log b - b - (a * Real.log a - a) ≤
      Real.log (b.factorial:ℝ) - Real.log (a.factorial:ℝ) := by
  induction b,h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have hb : 0 < (b:ℝ) := by exact_mod_cast ha.trans h
    have hh := Real.log_le_sub_one_of_pos (show 0 < ((b:ℝ)+1)/b by positivity)
    rw [Real.log_div (by positivity) hb.ne',le_sub_iff_add_le,le_div_iff₀ hb] at hh
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
      Nat.cast_succ]
    linarith

private theorem outer_ratio (m q : ℕ) (hq : 1 ≤ q) (h : 2*q ≤ m) :
    -4*(q:ℝ)^2/m ≤ 2*Real.log (m.factorial:ℝ) -
      Real.log ((m-q).factorial:ℝ) - Real.log ((m+q).factorial:ℝ) := by
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have h' : 2*(q:ℝ) ≤ m := by exact_mod_cast h
  have ht : 0 < (m:ℝ)-q := by linarith
  have hb := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+q)/(m-q:ℝ) by positivity)
  rw [Real.log_div (by positivity) ht.ne'] at hb
  have ht' : ((m:ℝ)+q)/(m-q:ℝ) - 1 ≤ 4*q/(m:ℝ) := by
    rw [sub_le_iff_le_add,div_le_iff₀ ht]
    field_simp
    nlinarith
  have hl : (q:ℝ) * Real.log (m-q:ℝ) ≤
      Real.log (m.factorial:ℝ) - Real.log ((m-q).factorial:ℝ) := by
    rw [← factorial_log_sum _ _ (Nat.sub_le _ _)]
    refine le_trans (le_of_eq ?_) (sum_le_sum (f := fun _ => Real.log (m-q:ℝ)) (fun i hi =>
      Real.log_le_log ht ?_))
    · rw [sum_const, Nat.card_Ioc, show m-(m-q)=q by omega,nsmul_eq_mul]
    rw [← Nat.cast_sub (show q ≤ m by omega)]
    exact Nat.cast_le.mpr (mem_Ioc.mp hi).1.le
  have hu : Real.log ((m+q).factorial:ℝ) - Real.log (m.factorial:ℝ) ≤
      (q:ℝ) * Real.log ((m:ℝ)+q) := by
    rw [← factorial_log_sum _ _ (Nat.le_add_right _ _)]
    refine (sum_le_sum (g := fun _ => Real.log ((m:ℝ)+q)) (fun i hi =>
      Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_le m |>.trans_lt (mem_Ioc.mp hi).1))
        (by exact_mod_cast (mem_Ioc.mp hi).2))).trans_eq ?_
    rw [sum_const,Nat.card_Ioc,Nat.add_sub_cancel_left,nsmul_eq_mul]
  have hg := mul_le_mul_of_nonneg_left (hb.trans ht') hq'.le
  linear_combination hg+hl+hu

/-- Combine the singular product and the pairing factor before estimating their logarithm. -/
theorem cliqueFactor (m q : ℕ) (hq : 1 ≤ q) (hm : 2*q ≤ m) :
    Real.exp (cliqueRate m q - 4*(q:ℝ)^2/m) ≤
      (Nat.factorial (2*q):ℝ) * pairings q / (2^q * (m:ℝ)^q) * singularProduct q m := by
  have hh := (singularFactor q m (by omega)).1
  have hp := pairings_pos q
  have hc : 0 < (((2*q).choose q):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have ht := Nat.choose_mul_factorial_mul_factorial (n:=2*q) (k:=q) (by omega)
  rw [show 2*q-q=q by omega] at ht
  have hc' := congrArg (fun k : ℕ => Real.log (k:ℝ)) ht
  simp only [Nat.cast_mul,Real.log_mul (by positivity : (((2*q).choose q):ℝ) * q.factorial ≠ 0)
    (by positivity : (q.factorial:ℝ) ≠ 0), Real.log_mul hc.ne'
      (by positivity : (q.factorial:ℝ) ≠ 0)] at hc'
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h := factorial_tangent q (2*q) hq (by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at h
  have hu := outer_ratio m q hq hm
  rw [hh, ← Real.le_log_iff_exp_le (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) hp.ne',
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul hc.ne' (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,log_pairings,cliqueRate]
  norm_num
  linear_combination 3*h + hu - hc'

end EdgeOrders
