module

public import SparseColours.DifferenceCoins

/-! Stability of forward differences under a uniform approximation on a finite interval. -/

@[expose] public section
open Function
noncomputable section

namespace SparseColours.Differences

open Real (sqrt exp)

variable {m n b L s k : ℕ} {c ε : ℝ} {f g : ℕ → ℝ}

/-- Only values between the endpoints enter a forward difference. -/
lemma error_bound (h : ∀ i, m ≤ i → i ≤ m+k*s → |f i - g i| ≤ ε) :
    |(fwdDiff s)^[k] f m - (fwdDiff s)^[k] g m| ≤ 2^k * ε := by
  induction k generalizing m with
  | zero => simpa using h m le_rfl (by omega)
  | succ k ih =>
    rw [Nat.succ_mul] at h
    rw [iterate_succ_apply',iterate_succ_apply',fwdDiff,fwdDiff,sub_sub_sub_comm]
    refine (abs_sub _ _).trans ?_
    have h₁ := ih (m:=m+s) (fun i hi hi' => h i (by omega) (by omega))
    have h₂ := ih (m:=m) (fun i hi hi' => h i hi (by omega))
    exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- The error from paths for which too few bystanders exist remains admissible
even when the order of the difference varies with the graph size. -/
private lemma exp_error (hc : 0 < c) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    exp (-c*n) ≤ sqrt ((k:ℝ)/(c*n)) ^ k := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let x := c*n/k
  have hx : 0 < x := by unfold x; positivity
  have h : exp (-x) ≤ sqrt ((k:ℝ)/(c*n)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul, mul_neg, Real.exp_neg,
      ← inv_div, inv_le_inv₀ (Real.exp_pos _) hx]
    push_cast
    linarith only [Real.add_one_le_exp (2*x),hx]
  rw [show -c*n = (k:ℝ)*(-x) by unfold x; field_simp,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h k

private lemma block_size (hc : 0 < c) (hn : 1 ≤ n) (hk : 1 ≤ k) (hb : c*n ≤ b) :
    2 / sqrt (((b/k:ℕ):ℝ)+1) ≤ 2 * sqrt ((k:ℝ)/(c*n)) := by
  have ht : (b:ℝ) < k*(((b/k:ℕ):ℝ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ b hk
  have h : 1 / (((b/k:ℕ):ℝ)+1) ≤ (k:ℝ)/(c*n) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact hb.trans ht.le
  have hu := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num : (0:ℝ) ≤ 2)
  rwa [Real.sqrt_div zero_le_one,Real.sqrt_one,← mul_div_assoc,mul_one] at hu

private lemma combine (hc : 0 < c) (hk : 1 ≤ k) :
    (2 * sqrt ((k:ℝ)/(c*n)))^k + (2 * sqrt ((k:ℝ)/(c*n)))^k ≤
      (4 / sqrt c * sqrt ((k:ℝ)/n))^k := by
  have h : (2:ℝ) ≤ 2^k := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk)
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [← mul_pow]
  congr 1
  rw [Real.sqrt_div (Nat.cast_nonneg k),Real.sqrt_mul hc.le,Real.sqrt_div (Nat.cast_nonneg k)]
  ring

/-- All the unit differences whose arguments lie in the approximation interval. -/
lemma approx_bound (hc : 0 < c) (hn : 1 ≤ n) (hk : 1 ≤ k) (hb : c*n ≤ b)
    (hm : m+k ≤ L) (h : BinApprox m L b (exp (-c*n)) f) :
    |(fwdDiff 1)^[k] f m| ≤ (4 / sqrt c * sqrt ((k:ℝ)/n))^k := by
  obtain ⟨g,hg,ha⟩ := h
  have he := error_bound (m:=0) (k:=k) (s:=1) (f:=fun i => f (i+m)) (g:=smooth b g)
    (ε:=exp (-c*n)) (fun i _ hi => by
      simpa only [smooth,Nat.add_sub_cancel] using ha (i+m) (by omega) (by omega))
  rw [fwdDiff_iter_comp_add, zero_add] at he
  have hu := block_bound (Nat.mul_div_le b k) hg 0
  refine le_trans ?_ (combine (n:=n) hc hk)
  have hp := abs_sub_le ((fwdDiff 1)^[k] f m) ((fwdDiff 1)^[k] (smooth b g) 0) 0
  simp only [sub_zero] at hp
  refine hp.trans (add_le_add (he.trans ?_) (hu.trans ?_))
  · rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (exp_error hc hn hk) (by positivity)
  · exact pow_le_pow_left₀ (by positivity) (block_size hc hn hk hb) k

end SparseColours.Differences
