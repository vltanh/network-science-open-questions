module

public import NetAccuracy.Budget
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite counting identities for the exploration tickets. -/

public section

namespace NetAccuracy

open Finset Function
open scoped BigOperators

variable {n m : ℕ}

/-- A uniform ticket below the threshold gives a discovery. -/
lemma step_sum (g : ℕ → ℕ) (k : ℕ) (hg : g k ≤ m) (H : ℕ → ℝ) :
    (∑ z : Fin m, H (step g k z.val)) =
      (g k : ℝ) * H (k+1) + ((m : ℝ) - g k) * H k := by
  have hc : #{z : Fin m | ¬z.val < g k} = m - g k := by
    have h := card_filter_add_card_filter_not (s := univ) (fun z : Fin m => z.val < g k)
    rw [prefix_card hg, card_fin] at h
    omega
  simp only [step, apply_ite H, sum_ite, sum_const, nsmul_eq_mul, prefix_card hg, hc,
    Nat.cast_sub hg]

lemma avoid_pos [NeZero n] : 0 < avoid n := by
  have h : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact div_pos h (add_pos h one_pos)

lemma avoid_lt_one (n : ℕ) : avoid n < 1 := by
  have h : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  exact (div_lt_one (by linarith : 0 < (n : ℝ)+1)).mpr (by linarith)

/-- Weighting the full transition by the remaining targets gives the reduced
transition times the previous weight and the one-draw avoidance probability. -/
lemma step_weight [NeZero n] (k : ℕ) (hk : k ≤ n) (H : ℕ → ℝ) :
    (𝔼 z : Fin (n*(n+1)), ((n : ℝ) - step (large n) k z.val) *
      H (step (large n) k z.val)) =
    ((n : ℝ) - k) * (avoid n * 𝔼 z : Fin (n*(n+1)), H (step (small n) k z.val)) := by
  rcases hk.eq_or_lt with h | h
  · subst k
    simp [step, large]
  have hg : large n k ≤ n*(n+1) := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ _)
  have he := step_sum (large n) k hg (fun y => ((n : ℝ) - y) * H y)
  rw [Fintype.expect_eq_sum_div_card, he, Fintype.expect_eq_sum_div_card,
    step_sum _ _ ((threshold_le n k).trans hg)]
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hp : (n : ℝ) + 1 ≠ 0 := by linarith
  simp only [Fintype.card_fin, large, small, avoid, Nat.cast_sub h.le,
    Nat.cast_sub (show k ≤ n-1 by omega), Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

variable {α : Type}

private def exchange (i : Fin m) :
    Equiv.Perm ((Fin m → α) × α) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := by simp
  right_inv p := by simp

/-- Resampling one coordinate of a uniform tape leaves every expectation invariant. -/
lemma resample [Fintype α] [Nonempty α] (i : Fin m) (H : (Fin m → α) → ℝ) :
    (𝔼 w, H w) = 𝔼 w, 𝔼 u, H (Function.update w i u) := by
  have h := Fintype.sum_equiv (exchange (α := α) i) (fun p => H p.1)
    (fun p => H (Function.update p.1 i p.2))
    (fun p => show H p.1 = H (Function.update (Function.update p.1 i p.2) i (p.1 i)) by simp)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [← sum_div, ← h]
  exact congrArg (fun x : ℝ => x / Fintype.card (Fin m → α))
    (mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm

end NetAccuracy
