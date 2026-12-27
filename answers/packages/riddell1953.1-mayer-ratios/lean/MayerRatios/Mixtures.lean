module

public import MayerRatios.Shift

/-! Comparison of consecutive coefficients in a nonnegative binomial mixture. -/

@[expose] public section

namespace MayerRatios

open Filter Topology
open scoped BigOperators Classical

noncomputable section

variable {t c ε : ℝ} {a : ℕ × ℕ → ℝ} {v : ℕ → ℝ} {n J : ℕ}

private theorem sum_offset {x y z : ℕ}
    (ht : 0 < t) (he : 0 < ε)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ l, HasSum (term t a l) (v l))
    (good : ∀ k m : ℕ, c * x ≤ m →
      (1 + ε) * weight t k m y < weight t k m x →
      (1 + ε / 2) ^ J * weight t k m x ≤ weight t k m z) :
    v x ≤ (1 + ε) * v y + rare t c a x + ((1 + ε / 2) ^ J)⁻¹ * v z := by
  let f (i : ℕ × ℕ) := if (i.2 : ℝ) < c * x then term t a x i else 0
  have hn : ∀ l i, 0 ≤ term t a l i := fun l i =>
    mul_nonneg (ha i) (weight_nonneg ht.le _ _ _)
  have hf : Summable f := by
    apply Summable.of_nonneg_of_le _ _ (hv x).summable
    · intro i
      unfold f
      split
      · exact hn _ _
      · exact le_rfl
    · intro i
      unfold f
      split
      · exact le_rfl
      · exact hn _ _
  have hf' : HasSum f (rare t c a x) := hf.hasSum
  apply hasSum_le _ (hv x) ((((hv y).mul_left (1 + ε)).add hf').add
    ((hv z).mul_left ((1 + ε / 2) ^ J)⁻¹))
  intro i
  change term t a x i ≤ (1 + ε) * term t a y i + f i +
    ((1 + ε / 2) ^ J)⁻¹ * term t a z i
  have h₁ := mul_nonneg (show 0 ≤ 1 + ε by positivity) (hn y i)
  have h₂ := mul_nonneg (show 0 ≤ ((1 + ε / 2) ^ J)⁻¹ by positivity) (hn z i)
  unfold f
  split
  · linarith
  · rename_i hh
    rcases le_or_gt (weight t i.1 i.2 x) ((1 + ε) * weight t i.1 i.2 y) with h | h
    · have hw : term t a x i ≤ (1 + ε) * term t a y i := by
        unfold term
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left h (ha i)
      linarith
    · have hw : term t a x i ≤ ((1 + ε / 2) ^ J)⁻¹ * term t a z i := by
        rw [le_inv_mul_iff₀ (by positivity)]
        unfold term
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (good _ _ (le_of_not_gt hh) h) (ha i)
      linarith

/-- With a unit mass cap, a sharp jump in either direction forces rare mass
or a contribution exponentially small in the window length. -/
theorem mixture_window
    (ht : 0 < t) (ht' : t ≤ 1) (he : 0 < ε) (he' : ε ≤ 1) (hc : 0 < c)
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ l, HasSum (term t a l) (v l))
    (cap : ∀ l, v l ≤ 1) (hJ : 24 * (J : ℝ) ≤ ε * t * c * n) (hn : J ≤ n) :
    v (n + 1) ≤ (1 + ε) * v n + rare t c a (n + 1) + ((1 + ε / 2) ^ J)⁻¹ ∧
    v n ≤ (1 + ε) * v (n + 1) + rare t c a n + ((1 + ε / 2) ^ J)⁻¹ := by
  constructor
  · refine le_trans (sum_offset (J := J) (c := c) (y := n) (z := n + 1 + J) ht he ha hv ?_) ?_
    · intro k m hm h
      apply amplify_forward ht ht' he he' h
      have hmn : c * n ≤ m := by push_cast at hm; linarith
      nlinarith only [hJ, mul_le_mul_of_nonneg_left hmn (show 0 ≤ ε * t by positivity)]
    · exact add_le_add_right (mul_le_of_le_one_right (by positivity) (cap _)) _
  · refine le_trans (sum_offset (J := J) (c := c) (y := n + 1) (z := n - J) ht he ha hv ?_) ?_
    · intro k m hm h
      apply amplify_backward ht ht' he he' h _ hn
      nlinarith only [hJ, mul_le_mul_of_nonneg_left hm (show 0 ≤ ε * t by positivity)]
    · exact add_le_add_right (mul_le_of_le_one_right (by positivity) (cap _)) _

end

end MayerRatios
