module

public import NetAccuracy.Deletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The scalar recursion bounds the true breadth-first mean, uniformly in the
degree list and the time horizon. -/

public section

namespace NetAccuracy

open Finset
open scoped BigOperators

private lemma jensen {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    Real.exp (𝔼 i, f i) ≤ 𝔼 i, Real.exp (f i) := by
  let b := 𝔼 i, f i
  have h (i : ι) : Real.exp b * (f i - b + 1) ≤ Real.exp (f i) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos b).le).trans
    rw [← Real.exp_add, add_sub_cancel]
  have he := expect_le_expect (s := univ) (fun i _ => h i)
  rw [← mul_expect, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    Fintype.expect_const, show (𝔼 i, f i) = b from rfl, sub_self, zero_add, mul_one] at he
  exact he

variable {n : ℕ}

lemma density_nonneg (d : Fin (n+1) → ℕ) : 0 ≤ density d :=
  expect_nonneg fun _ _ => Nat.cast_nonneg _

lemma density_pos (d : Fin (n+1) → ℕ) (hd : 0 < ∑ i, d i) : 0 < density d := by
  unfold density
  rw [Fintype.expect_eq_sum_div_card, ← Nat.cast_sum]
  exact div_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr Fintype.card_pos)

variable [NeZero n]

private lemma budget_jensen (d : Fin (n+1) → ℕ) (t : ℕ) :
    n * Real.exp (Real.log (avoid n) * (density d * expected (small n) d t)) ≤
      missed d t := by
  let f := fun (σ : Equiv.Perm (Fin (n+1))) (w : Tape n (∑ i, d i)) =>
    (used (d ∘ σ) (visits (small n) w) t : ℝ)
  have hh : Real.log (avoid n) < 0 := Real.log_neg avoid_pos (avoid_lt_one _)
  have h := mul_le_mul_of_nonpos_left (budget_bound d t) hh.le
  apply le_trans (b := n * Real.exp (Real.log (avoid n) * 𝔼 σ, 𝔼 w, f σ w))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (Nat.cast_nonneg _))
  unfold missed
  simp_rw [mul_expect]
  refine le_trans (mul_le_mul_of_nonneg_left (jensen _) (Nat.cast_nonneg _)) ?_
  rw [mul_expect]
  apply expect_le_expect
  intro σ _
  refine le_trans (mul_le_mul_of_nonneg_left (jensen _) (Nat.cast_nonneg _)) ?_
  rw [mul_expect]
  apply expect_le_expect
  intro w _
  unfold f
  rw [mul_comm (Real.log _), Real.exp_natCast_mul, Real.exp_log avoid_pos]

private lemma reduced_upper (d : Fin (n+1) → ℕ) (t : ℕ) :
    mean d (t+1) ≤ update n (density d) (expected (small n) d t) := by
  have h := budget_jensen d t
  rw [← deletion] at h
  exact le_sub_comm.mp h

private lemma update_mono {a : ℝ} (ha : 0 ≤ a) : Monotone (update n a) := by
  intro x y hxy
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hxy ha)
    (Real.log_neg avoid_pos (avoid_lt_one _)).le

private lemma update_strict {a : ℝ} (ha : 0 < a) : StrictMono (update n a) := by
  intro x y hxy
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr (NeZero.pos n))
  apply Real.exp_lt_exp.mpr
  exact mul_lt_mul_of_neg_left (mul_lt_mul_of_pos_left hxy ha)
    (Real.log_neg avoid_pos (avoid_lt_one _))

/-- One step of the scalar approximation bounds the next mean from above. -/
theorem step_upper (d : Fin (n+1) → ℕ) (t : ℕ) :
    mean d (t+1) ≤ update n (density d) (mean d t) :=
  (reduced_upper d t).trans (update_mono (density_nonneg d) (expected_le d t))

/-- Strict overestimation starts no later than the second step for positive budgets. -/
theorem step_strict (d : Fin (n+1) → ℕ) (t : ℕ) (hd : 0 < ∑ i, d i) :
    mean d (t+2) < update n (density d) (mean d (t+1)) :=
  lt_of_le_of_lt (reduced_upper d (t+1))
    (update_strict (density_pos d hd) (deletion_strict d t hd))

lemma mean_zero (d : Fin (n+1) → ℕ) : mean d 0 = 1 := by
  simp [mean, expected, reached]

/-- Iterating the scalar recursion bounds the whole sequence of true means. -/
theorem prediction_upper (d : Fin (n+1) → ℕ) (t : ℕ) :
    mean d t ≤ prediction n (density d) t := by
  induction t with
  | zero => rw [mean_zero, prediction]
  | succ t ih =>
    rw [prediction]
    exact (step_upper d t).trans (update_mono (density_nonneg d) ih)

/-- A fixed point above the seed count strictly bounds the mean from depth two
onward when the budget is positive. -/
theorem fixed_upper (d : Fin (n+1) → ℕ) (t : ℕ) (hd : 0 < ∑ i, d i)
    (r : ℝ) (hr : 1 ≤ r) (heq : update n (density d) r = r) :
    mean d (t+2) < r := by
  have h (s : ℕ) : mean d s ≤ r := by
    induction s with
    | zero => rwa [mean_zero]
    | succ s ih =>
      exact (step_upper d s).trans ((update_mono (density_nonneg d) ih).trans_eq heq)
  exact lt_of_lt_of_le (step_strict d t hd)
    ((update_mono (density_nonneg d) (h (t+1))).trans_eq heq)

end NetAccuracy
