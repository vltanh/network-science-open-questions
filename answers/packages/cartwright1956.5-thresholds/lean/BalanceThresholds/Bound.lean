module

public import BalanceThresholds.Levels
import Mathlib.Tactic.Linarith

@[expose] public section
open Finset

namespace BalanceThresholds

variable {E X : Type} [DecidableEq E] [Fintype E] [Nonempty X]
  {keep : X → Finset E} {k : ℕ} {C : Finset (Finset E)}
  {S J : Finset E} {width : Finset E → ℝ}

theorem maximal_cost (hk : 1 ≤ k) (h : Extendible keep k) {x : X}
    (mx : MaxOn keep S (S ∩ keep x)) : #(S \ keep x) ≤ k * deficit keep S := by
  obtain ⟨y, eq⟩ := deficit_attained keep S
  have ub := rejection_bound hk h mx (inter_subset_left (s₁ := S) (s₂ := keep y))
    (show Fits keep (S ∩ keep y) from ⟨y, inter_subset_right⟩)
  have diff (T : Finset E) : S \ (S ∩ T) = S \ T := by ext; grind
  rwa [diff, diff, eq] at ub

/-- Layerwise minimization is a lower bound for every state. See `lem:area`. -/
theorem area_le (keep : X → Finset E) (hw : ∀ S ∈ C, 0 ≤ width S) :
    area keep C width ≤ optimum keep C width := by
  obtain ⟨x, hx⟩ := optimum_attained keep C width
  rw [← hx]
  exact sum_le_sum fun S hs =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (deficit_le keep S x)) (hw S hs)

/-- A single state controls every calibration on the same chain. See `thm:chain`. -/
theorem uniform_bound (hk : 1 ≤ k) (h : Single keep k) (chain : Nested C) :
    ∃ x, (∀ S ∈ C, #(S \ keep x) ≤ k * deficit keep S) ∧
    ∀ w : Finset E → ℝ, (∀ S ∈ C, 0 ≤ w S) →
      loss keep C w x ≤ (k : ℝ) * area keep C w := by
  obtain ⟨x, mx⟩ := simultaneous keep chain
  have ext := (single_iff_extendible hk).mp h
  have bound := fun S hs => maximal_cost hk ext (mx S hs)
  refine ⟨x, bound, fun w hw => ?_⟩
  unfold area loss
  rw [mul_sum]
  refine sum_le_sum fun S hs => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast bound S hs : (#(S \ keep x) : ℝ) ≤ (k : ℝ) * deficit keep S)
    (hw S hs)

/-- The threshold area bounds the weighted optimum within the exchange
    parameter. See `thm:factor`. -/
theorem factor_bound (hk : 1 ≤ k) (h : Single keep k) (chain : Nested C)
    (hw : ∀ S ∈ C, 0 ≤ width S) :
    area keep C width ≤ optimum keep C width ∧
    optimum keep C width ≤ (k : ℝ) * area keep C width := by
  obtain ⟨x, _, hx⟩ := uniform_bound hk h chain
  exact ⟨area_le _ hw, (optimum_le _ _ _ x).trans (hx _ hw)⟩

/-- A cap relative to the lowest strength bounds the ratio independently
    of the exchange parameter. See `prop:cap`. -/
theorem cap_bound (keep : X → Finset E) (hw : ∀ T ∈ C, 0 ≤ width T)
    (hs : S ∈ C) (largest : ∀ T ∈ C, T ⊆ S)
    (unit : 1 ≤ width S) {R : ℝ} (hr : 0 ≤ R)
    (cap : ∀ e ∈ S, strength C width e ≤ R) :
    optimum keep C width ≤ R * area keep C width := by
  obtain ⟨x, hx⟩ := deficit_attained keep S
  have lb : (deficit keep S : ℝ) ≤ area keep C width := by
    calc
      _ ≤ width S * deficit keep S := le_mul_of_one_le_left (Nat.cast_nonneg _) unit
      _ ≤ _ := single_le_sum (f := fun T => width T * deficit keep T)
        (fun T ht => mul_nonneg (hw T ht) (Nat.cast_nonneg _)) hs
  have repr : loss keep C width x = ∑ e ∈ S \ keep x, strength C width e := by
    unfold loss strength
    rw [sum_comm (s := S \ keep x)]
    refine sum_congr rfl fun T ht => ?_
    rw [← sum_filter]
    have sub := largest T ht
    rw [show ((S \ keep x).filter (· ∈ T)) = T \ keep x by ext; grind]
    rw [sum_const, nsmul_eq_mul, mul_comm]
  calc
    _ ≤ loss keep C width x := optimum_le _ _ _ _
    _ = _ := repr
    _ ≤ ∑ _e ∈ S \ keep x, R := sum_le_sum fun e he => cap e (mem_sdiff.mp he).1
    _ = R * deficit keep S := by rw [sum_const, nsmul_eq_mul, hx, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left lb hr

end BalanceThresholds
