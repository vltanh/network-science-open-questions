module

public import LabelEntropy.Scales

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace LabelEntropy

variable {V : Type}

/-- Control absolute log probability error by expected redundancy. See `lem:regret`. -/
theorem codeRegret {X : Type} [Fintype X] (p q : X → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (hm : ∑ x, q x ≤ 1) :
    ∑ x, p x * |Real.log (p x) - Real.log (q x)| ≤
      (∑ x, p x * (Real.log (p x) - Real.log (q x))) + 2 := by
  calc
    _ ≤ ∑ x, (p x * (Real.log (p x) - Real.log (q x)) + 2 * q x) := by
      refine sum_le_sum fun x _ ↦ ?_
      have hp' := hp x
      have hq' := hq x
      rcases le_total (Real.log (q x)) (Real.log (p x)) with g|g
      · rw [abs_of_nonneg (sub_nonneg.mpr g)]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr g)]
        have h := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos hq' hp')) hp'.le
        rw [Real.log_div hq'.ne' hp'.ne',
          show p x * (q x / p x - 1) = q x - p x by field_simp] at h
        linarith
    _ ≤ _ := by rw [sum_add_distrib, ← mul_sum]; linarith

/-- Amplify a joint failure bound without independence. See `lem:majority`. -/
theorem majority {X : Type} [Fintype X] (p : X → ℝ) (b : ℕ) (bad : X → Finset (Fin b))
    (hp : ∀ x, 0 ≤ p x)
    (h : ∀ S : Finset (Fin b), (∑ x, if S ⊆ bad x then p x else 0) ≤ (1 / 16 : ℝ) ^ S.card) :
    (∑ x, if b ≤ 2 * (bad x).card then p x else 0) ≤ (1 / 2 : ℝ) ^ b := by
  let g (x : X) (S : Finset (Fin b)) :=
    if b ≤ 2 * S.card then if bad x = S then p x else 0 else 0
  have hg (S : Finset (Fin b)) : ∑ x, g x S ≤ (1 / 4 : ℝ) ^ b := by
    by_cases hb : b ≤ 2 * S.card
    · calc
        _ ≤ ∑ x, if S ⊆ bad x then p x else 0 := by
          refine sum_le_sum fun x _ ↦ ?_
          unfold g
          rw [ite_eq_left hb]
          by_cases he : bad x = S
          · simp [he]
          · rw [ite_eq_right he]; split <;> simp [hp x]
        _ ≤ (1 / 16 : ℝ) ^ S.card := h S
        _ = (1 / 4 : ℝ) ^ (2 * S.card) := by rw [pow_mul]; norm_num
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    · simp [g, hb]
  calc
    _ = ∑ x, ∑ S, g x S := by
      refine sum_congr rfl fun x _ ↦ ?_
      have he (S : Finset (Fin b)) :
          g x S = if bad x = S then (if b ≤ 2 * S.card then p x else 0) else 0 := by
        by_cases e : bad x = S <;> simp [g, e]
      simp_rw [he]
      simp
    _ ≤ ∑ _ : Finset (Fin b), (1 / 4 : ℝ) ^ b := by
      rw [sum_comm]
      exact sum_le_sum fun S _ ↦ hg S
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
      norm_num

end LabelEntropy
