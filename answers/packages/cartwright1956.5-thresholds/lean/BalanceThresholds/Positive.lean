module

public import BalanceThresholds.Calibration
import Mathlib.Tactic.Linarith

@[expose] public section
open Finset

namespace BalanceThresholds

variable {E X : Type} [DecidableEq E] [Fintype E] [Nonempty X]
  {keep : X → Finset E} {k : ℕ} {C : Finset (Finset E)}
  {S J : Finset E} {width : Finset E → ℝ}

/-- If the global factor is attained, every positive layer attains the
    cardinality ratio on a maximal feasible subset. See `prop:necessary`. -/
theorem tight_layer (hk : 1 ≤ k) (h : Single keep k) (chain : Nested C)
    (hw : ∀ T ∈ C, 0 ≤ width T) (hs : S ∈ C) (pos : 0 < width S)
    (tight : optimum keep C width = (k : ℝ) * area keep C width) :
    ∃ J, MaxOn keep S J ∧ #(S \ J) = k * deficit keep S := by
  obtain ⟨x, mx⟩ := simultaneous keep chain
  have ext := (single_iff_extendible hk).mp h
  have bound := fun T ht => maximal_cost hk ext (mx T ht)
  refine ⟨S ∩ keep x, mx _ hs, ?_⟩
  rw [show S \ (S ∩ keep x) = S \ keep x by ext; grind]
  apply le_antisymm (bound S hs)
  by_contra! lt
  have below : loss keep C width x < (k : ℝ) * area keep C width := by
    unfold loss area
    rw [mul_sum]
    apply sum_lt_sum
    · intro T ht
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast bound T ht) (hw T ht)
    · refine ⟨S, hs, ?_⟩
      rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast lt) pos
  exact below.not_ge (tight ▸ optimum_le _ _ _ x)

omit [Nonempty X] in
theorem surcharge_floor (hk : 1 ≤ k) (h : Single keep k) (mx : MaxOn keep S J)
    (x : X) : #(S \ J) ≤ #(S \ keep x) + (k-1) * #(J \ keep x) := by
  let B := S ∩ keep x
  have sub : B ⊆ S := inter_subset_left
  have d := difference_bound ((single_iff_extendible hk).mp h) mx sub
    (show Fits keep B from ⟨x, inter_subset_right⟩)
  have eq₁ := card_sdiff_add_card B J
  have eq₂ := card_sdiff_add_card J B
  rw [union_comm] at eq₁
  have eq₃ := card_sdiff_add_card_eq_card mx.1
  have eq₄ := card_sdiff_add_card_eq_card sub
  have inner := mx.1
  rw [show S \ keep x = S \ B by unfold B; ext; grind,
      show J \ keep x = J \ B by unfold B; ext; grind,
      Nat.sub_mul, Nat.one_mul]
  have low := Nat.le_mul_of_pos_left #(J \ B) hk
  omega

/-- A restriction attaining the maximal repair ratio realizes the weighted
    factor on that very support, up to the strength cap. See `prop:sufficient`. -/
theorem tight_support (hk : 1 ≤ k) (h : Single keep k)
    (mx : MaxOn keep S J) (ne : J ≠ S) (tight : #(S \ J) = k * deficit keep S)
    {r : ℝ} (hr : 1 ≤ r) (cap : r ≤ k) :
    area keep {S,J} (surcharge S r) = deficit keep S ∧
    optimum keep {S,J} (surcharge S r) = r * deficit keep S := by
  have sub := mx.1
  have small (x : X) : (#(J \ keep x) : ℝ) ≤ #(S \ keep x) :=
    Nat.cast_le.mpr (card_le_card (by grind))
  refine ⟨by simp [area, surcharge, ne, Ne.symm ne, mx.2.1.zero], le_antisymm ?_ ?_⟩
  · obtain ⟨x, hx⟩ := deficit_attained keep S
    apply (optimum_le _ _ _ x).trans
    rw [cost_formula ne, ← hx]
    linarith [mul_le_mul_of_nonneg_left (small x) (sub_nonneg.mpr hr)]
  · obtain ⟨x, hx⟩ := optimum_attained keep {S,J} (surcharge S r)
    rw [← hx, cost_formula ne]
    by_cases large : (deficit keep S : ℝ) ≤ #(J \ keep x)
    · linarith [small x, mul_le_mul_of_nonneg_left large (le_trans zero_le_one hr)]
    · have lo := surcharge_floor hk h mx x
      rw [tight] at lo
      have lo' : (k : ℝ) * deficit keep S ≤
          #(S \ keep x) + (↑(k-1) : ℝ) * #(J \ keep x) := by exact_mod_cast lo
      rw [Nat.cast_sub hk, Nat.cast_one] at lo'
      linarith [mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr (le_of_not_ge large))]

end BalanceThresholds
