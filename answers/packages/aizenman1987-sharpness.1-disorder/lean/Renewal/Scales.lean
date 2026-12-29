module

public import Renewal.Grid

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace Renewal

variable {V : Type}

/-- Every polynomial weight is summable against an upper stretched tail. See `lem:moments`. -/
theorem moments (q : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (hq : stretched q a)
    (m : ℕ) : Summable (fun n : ℕ => (n : ℝ)^m * q n) := by
  let b := a / 2
  have hb : 0 < b := by unfold b; linarith
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (((m:ℝ)+2) / b) 1 one_pos).comp
    ((tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply Summable.of_norm_bounded_eventually ((Real.summable_nat_rpow (p := -2)).mpr (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hq b (a+1) hb (by unfold b; linarith) (by linarith),
    ht.eventually_lt_const (show (0:ℝ) < 1 from one_pos), Filter.eventually_gt_atTop 0]
    with n h h' hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hq' := (Real.exp_pos _).le.trans h.1
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hq'), Real.rpow_neg hn'.le]
  apply (mul_le_mul_of_nonneg_left h.2 (by positivity : 0 ≤ (n : ℝ)^m)).trans
  change ((n:ℝ)^b)^(((m:ℝ)+2)/b) * Real.exp (-1 * ((n:ℝ)^b)) < 1 at h'
  rw [← Real.rpow_mul hn'.le, mul_div_cancel₀ _ hb.ne', Real.rpow_add hn',
    Real.rpow_natCast, neg_one_mul] at h'
  rw [← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hn' _), mul_right_comm]
  exact h'.le

/-- A subunit stretched exponent rules out exponential decay. See `lem:slower`. -/
theorem slower (q : ℕ → ℝ) (a : ℝ) (ha : 0 < a) (hb : a < 1)
    (hq : stretched q a) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, Real.exp (-(c*n)) < q n := by
  let d := (a+1)/2
  have hd : a < d := by unfold d; linarith
  have ht := (tendsto_rpow_neg_atTop (show 0 < 1 - d by unfold d; linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hq (a/2) d (by linarith) (by linarith) hd, ht.eventually_lt_const hc,
    Filter.eventually_gt_atTop 0] with n h h' hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  change (n:ℝ) ^ (-(1-d)) < c at h'
  rw [neg_sub, Real.rpow_sub_one hn'.ne'] at h'
  exact lt_of_lt_of_le (Real.exp_lt_exp.mpr (neg_lt_neg ((div_lt_iff₀ hn').mp h'))) h.1

end Renewal
