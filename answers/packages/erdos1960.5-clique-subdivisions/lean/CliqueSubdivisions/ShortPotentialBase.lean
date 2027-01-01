module

public import CliqueSubdivisions.Defs

@[expose] public section

namespace CliqueSubdivisions.Short

open Finset Filter Topology
open scoped Classical BigOperators

noncomputable section

/-- Reciprocal size weight of a nonempty frontier. An extinct search has weight zero. -/
def weight : ℕ → ℝ
  | 0 => 0
  | k+1 => if k = 0 then 1 else weight k * (1 - 1 / (2*(k:ℝ)))

def base (lam τ : ℝ) := 1 + (1-τ)*lam/2

/-- At depth d there are k pending slots, h of them at depth d+1. -/
def potential (Q : ℝ) (d k h : ℕ) :=
  weight k * Q^d * (1 + (Q-1)*h/k)

/-- A common bound for outcomes which consume one or two pending slots. -/
def collision (Q : ℝ) (d k h : ℕ) :=
  potential Q d k h + 16 * (weight k * Q^d / k)

variable {Q lam τ p q : ℝ} {d k h M : ℕ}

lemma weight_step (hk : 0 < k) :
    weight (k+1) = weight k * (1 - 1 / (2*(k:ℝ))) := by
  rw [weight,ite_eq_right hk.ne']

lemma weight_pos (hk : 0 < k) : 0 < weight k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [weight]
  | succ k hk ih =>
    rw [weight_step hk]
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact mul_pos ih (sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith)))

lemma weight_nonneg (k : ℕ) : 0 ≤ weight k := by
  rcases Nat.eq_zero_or_pos k with rfl|hp
  · rw [weight]
  exact (weight_pos hp).le

private lemma weight_square (hk : 2 ≤ k) :
    1/4 ≤ ((k:ℝ)-1) * (weight k)^2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [weight]
  | succ k hk ih =>
    have hpos : 0 < k := by omega
    have h : 0 < (k:ℝ) := Nat.cast_pos.mpr hpos
    calc
      _ ≤ ((k:ℝ)-1) * (weight k)^2 := ih
      _ ≤ ((k:ℝ)-1) * (weight k)^2 + (weight k)^2 / (4*k) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by
        rw [weight_step hpos,Nat.cast_add,Nat.cast_one]
        field_simp
        ring

theorem weight_lower (hk : 0 < k) (hm : k ≤ M) :
    1 / (2 * Real.sqrt (M:ℝ)) ≤ weight k := by
  have hM : 0 < (M:ℝ) := Nat.cast_pos.mpr (hk.trans_le hm)
  have hw := weight_pos hk
  have hs : 1/4 ≤ (M:ℝ) * (weight k)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _))
    rcases eq_or_lt_of_le (show 1 ≤ k from hk) with h|h
    · rw [← h]
      norm_num [weight]
    exact (weight_square h).trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
      (sq_nonneg _))
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hM.le]
  linarith only [hs]

theorem potential_zero (Q : ℝ) (d h : ℕ) : potential Q d 0 h = 0 := by
  simp [potential,weight]

theorem potential_initial (Q : ℝ) : potential Q 0 1 0 = 1 := by
  simp [potential,weight]

theorem potential_nonneg (hq : 1 ≤ Q) (d k h : ℕ) : 0 ≤ potential Q d k h := by
  have hw := weight_nonneg k
  have ht := sub_nonneg.mpr hq
  unfold potential
  positivity

theorem rollover (Q : ℝ) (d : ℕ) (hk : 0 < k) :
    potential Q d k k = potential Q (d+1) k 0 := by
  have hk' : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  simp only [potential,Nat.cast_zero,mul_zero,zero_div,add_zero,mul_one,pow_succ,
    mul_div_cancel_right₀ _ hk']
  ring

theorem potential_lower (hq : 1 ≤ Q) (hk : 0 < k) (hm : k ≤ M) (d h : ℕ) :
    Q^d / (2 * Real.sqrt (M:ℝ)) ≤ potential Q d k h := by
  have ht := sub_nonneg.mpr hq
  have hw := weight_pos hk
  calc
    _ = (1 / (2 * Real.sqrt (M:ℝ))) * Q^d := by ring
    _ ≤ weight k * Q^d := mul_le_mul_of_nonneg_right (weight_lower hk hm) (by positivity)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))

theorem base_bounds (ht : 0 < τ) (ht' : τ ≤ 1/4) (hl : 0 < lam) (hl' : lam ≤ τ/8) :
    1 ≤ base lam τ ∧ base lam τ ≤ 1+1/32 := by
  unfold base
  constructor
  · have : 0 ≤ 1-τ := by linarith
    exact le_add_of_nonneg_right (by positivity)
  linarith only [ht',hl',mul_pos ht hl]

end

end CliqueSubdivisions.Short
