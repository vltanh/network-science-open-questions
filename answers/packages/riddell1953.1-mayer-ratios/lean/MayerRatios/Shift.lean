module

public import MayerRatios.Defs

/-! Exponential amplification of a binomial weight away from its mode. -/

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {t ε : ℝ} {k m n J : ℕ}

theorem weight_nonneg (ht : 0 ≤ t) (k m n : ℕ) : 0 ≤ weight t k m n := by
  unfold weight
  split <;> positivity

theorem weight_support (h : 0 < weight t k m n) : k ≤ n ∧ n ≤ k + m := by
  unfold weight at h
  split at h
  · rename_i hk
    refine ⟨hk, ?_⟩
    by_contra! hm
    simp [Nat.choose_eq_zero_of_lt (show m < n - k by omega)] at h
  · exact False.elim (lt_irrefl _ h)

theorem weight_step (t : ℝ) (k m n : ℕ) :
    ((n : ℝ) + 1 - k) * weight t k m (n + 1) =
    t * ((k : ℝ) + m - n) * weight t k m n := by
  by_cases h : k ≤ n
  · have hs : n + 1 - k = n - k + 1 := by omega
    rw [weight, ite_eq_left (by omega), weight, ite_eq_left h, hs, pow_succ]
    by_cases hm : n - k ≤ m
    · have hp := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq m (n - k))
      push_cast [Nat.cast_sub h, Nat.cast_sub hm] at hp
      linear_combination t ^ (n - k) * t * hp
    · simp [Nat.choose_eq_zero_of_lt (show m < n - k by omega),
        Nat.choose_eq_zero_of_lt (show m < n - k + 1 by omega)]
  · by_cases he : k = n + 1
    · subst k
      simp [weight]
    · simp [weight, h, show ¬ k ≤ n + 1 by omega]

private theorem margin {X Y S : ℝ} (h0 : 0 ≤ Y)
    (he : 0 < ε) (he' : ε ≤ 1) (hm : S ≤ X + Y) (h : (1 + ε) * Y ≤ X) :
    ε * S / 8 ≤ X - (1 + ε / 2) * Y := by
  have hy : Y ≤ X := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hm he.le, mul_nonneg (sub_nonneg.mpr he')
    (sub_nonneg.mpr hy)]

private theorem forward_slope
    (ht : 0 < t) (ht' : t ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (h : (1 + ε) * weight t k m n < weight t k m (n + 1)) :
    (k : ℝ) ≤ n + 1 ∧
    ε * t * m / 8 ≤ t * ((k : ℝ) + m - n) - (1 + ε / 2) * ((n : ℝ) + 1 - k) := by
  have h0 := weight_nonneg ht.le k m n
  have h1 : 0 < weight t k m (n + 1) := by nlinarith
  obtain ⟨hl, hu⟩ := weight_support h1
  have hl' : (k : ℝ) ≤ n + 1 := by exact_mod_cast hl
  have hu' : (n : ℝ) + 1 ≤ k + m := by exact_mod_cast hu
  refine ⟨hl', ?_⟩
  rw [mul_assoc ε t (m : ℝ)]
  apply margin (sub_nonneg.mpr hl') he he'
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hl')]
  · by_cases hh : (k : ℝ) = n + 1
    · rw [hh, sub_self, mul_zero]
      exact mul_nonneg ht.le (by linarith)
    · have ha := sub_pos.mpr (lt_of_le_of_ne hl' hh)
      have hb : 0 < weight t k m n := by
        by_contra! hz
        have hz' := le_antisymm hz h0
        have hp := weight_step t k m n
        rw [hz', mul_zero] at hp
        exact (mul_pos ha h1).ne' hp
      apply le_of_mul_le_mul_right _ hb
      have hp := weight_step t k m n
      nlinarith only [hp, mul_lt_mul_of_pos_left h ha]

private theorem backward_slope
    (ht : 0 < t) (ht' : t ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (h : (1 + ε) * weight t k m (n + 1) < weight t k m n) :
    (n : ℝ) ≤ k + m ∧
    ε * t * m / 8 ≤ (n : ℝ) + 1 - k - (1 + ε / 2) * (t * ((k : ℝ) + m - n)) := by
  have h0 := weight_nonneg ht.le k m (n + 1)
  have h1 : 0 < weight t k m n := by nlinarith
  obtain ⟨hl, hu⟩ := weight_support h1
  have hl' : (k : ℝ) ≤ n := by exact_mod_cast hl
  have hu' : (n : ℝ) ≤ k + m := by exact_mod_cast hu
  have hB := mul_nonneg ht.le (sub_nonneg.mpr hu')
  refine ⟨hu', ?_⟩
  rw [mul_assoc ε t (m : ℝ)]
  apply margin hB he he'
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hl')]
  · have hA : 0 < (n : ℝ) + 1 - k := by linarith
    apply le_of_mul_le_mul_right _ h1
    have hp := weight_step t k m n
    nlinarith only [congrArg ((1 + ε) * ·) hp, mul_lt_mul_of_pos_left h hA]

/-- A forward jump at least ε above the current size forces growth over a window. -/
theorem amplify_forward
    (ht : 0 < t) (ht' : t ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (h : (1 + ε) * weight t k m n < weight t k m (n + 1))
    (hJ : 24 * (J : ℝ) ≤ ε * t * m) :
    (1 + ε / 2) ^ J * weight t k m (n + 1) ≤ weight t k m (n + 1 + J) := by
  obtain ⟨h₁, h₂⟩ := forward_slope ht ht' he he' h
  induction J with
  | zero => simp
  | succ j ih =>
    push_cast at hJ
    have hj := ih (by linarith)
    have h₃ : 0 < ((↑(n + 1 + j) : ℝ) + 1 - k) := by push_cast; linarith
    have h₄ : (1 + ε / 2) * ((↑(n + 1 + j) : ℝ) + 1 - k) ≤
        t * ((k : ℝ) + m - ↑(n + 1 + j)) := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ (j : ℝ) by positivity),
        mul_nonneg (sub_nonneg.mpr he') (show 0 ≤ (j : ℝ) by positivity)]
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left hj (by positivity))
    apply le_of_mul_le_mul_left _ h₃
    rw [weight_step]
    nlinarith only [mul_le_mul_of_nonneg_right h₄ (weight_nonneg ht.le k m (n + 1 + j))]

/-- The opposite jump forces a large earlier coefficient of the same product. -/
theorem amplify_backward
    (ht : 0 < t) (ht' : t ≤ 1) (he : 0 < ε) (he' : ε ≤ 1)
    (h : (1 + ε) * weight t k m (n + 1) < weight t k m n)
    (hJ : 24 * (J : ℝ) ≤ ε * t * m) (hn : J ≤ n) :
    (1 + ε / 2) ^ J * weight t k m n ≤ weight t k m (n - J) := by
  obtain ⟨h₁, h₂⟩ := backward_slope ht ht' he he' h
  induction J with
  | zero => simp
  | succ j ih =>
    push_cast at hJ
    have hj := ih (by linarith) (by omega)
    have h₃ : 0 < t * ((k : ℝ) + m - ↑(n - (j + 1))) := by
      rw [Nat.cast_sub hn, Nat.cast_add_one]
      exact mul_pos ht (by linarith)
    have h₄ : (1 + ε / 2) * (t * ((k : ℝ) + m - ↑(n - (j + 1)))) ≤
        (↑(n - (j + 1)) : ℝ) + 1 - k := by
      rw [Nat.cast_sub hn, Nat.cast_add_one]
      have hm : (1 + ε / 2) * t ≤ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ (j : ℝ) + 1 by positivity)]
    rw [pow_succ', mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left hj (by positivity))
    apply le_of_mul_le_mul_left _ h₃
    have hr := weight_step t k m (n - (j + 1))
    rw [show n - (j + 1) + 1 = n - j by omega] at hr
    rw [← hr]
    nlinarith only [mul_le_mul_of_nonneg_right h₄ (weight_nonneg ht.le k m (n - j))]

end

end MayerRatios
