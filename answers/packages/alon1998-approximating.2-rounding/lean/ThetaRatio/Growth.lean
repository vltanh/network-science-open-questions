module

public import ThetaRatio.Estimate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ThetaRatio



private theorem inductiveStep (q F B H G : ℝ) (hq : 3 ≤ q)
    (hG : (q - 1) * (G - H) ≤ 2)
    (ih : 3 * B ≤ q * (G + 30))
    (h : q * F ≤ (q - 2) * B + q * (H + 28)) :
    3 * F ≤ (q + 1) * (H + 30) := by
  have d : (q - 2) * (G - H) ≤ 2 := by
    rcases le_total H G with h₁ | h₁
    · linarith
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
        (by norm_num)
  have q0 : 0 < q := by linarith
  apply le_of_mul_le_mul_left _ q0
  linarith [mul_le_mul_of_nonneg_left d q0.le,
    mul_le_mul_of_nonneg_left ih (show 0 ≤ q - 2 by linarith)]

/-- The vector coloring recurrence with a moving independence parameter. See `thm:order`. -/
theorem orderBound (F H : ℕ → ℝ) (Q : ℕ) (hq : 2 ≤ Q) (hp : profile F H Q) :
    3 * F Q ≤ ((Q : ℝ) + 1) * (H Q + 30) := by
  induction Q with
  | zero => omega
  | succ k ih =>
    rcases hp with ⟨hb, hs⟩
    by_cases hk : 2 ≤ k
    · have hp' : profile F H k := ⟨hb, fun i hi hu => hs i hi (hu.trans k.le_succ)⟩
      have hq' : 3 ≤ k + 1 := by omega
      have hR : (3 : ℝ) ≤ ↑(k + 1 : ℕ) := by exact_mod_cast hq'
      have hI : 3 * F k ≤ (↑(k + 1 : ℕ) : ℝ) * (H k + 30) := by
        simpa using ih hk hp'
      obtain ⟨hn, hd, he⟩ := hs _ hq' le_rfl
      rw [Nat.add_sub_cancel] at hd
      rcases he with he | law
      · nlinarith [mul_nonneg (sub_nonneg.mpr hR) hn]
      · obtain ⟨w⟩ := law
        exact inductiveStep _ _ _ _ _ hR hd hI (roundStep _ _ _ _ hR w)
    · have h : k + 1 = 2 := by omega
      rw [h]
      norm_num
      linarith

/-- A level set controls the sum of bounded scores. See `lem:scores`. -/
theorem highScores {n : ℕ} (x : Fin n → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hu : ∀ i, x i ≤ 1) :
    ∑ i, x i ≤ n * c + ((univ.filter (fun i => c ≤ x i)).card : ℝ) := by
  have h₁ : ∑ i, x i ≤ ∑ i, (c + if c ≤ x i then (1:ℝ) else 0) := by
    apply sum_le_sum
    intro i _
    split_ifs with h
    · linarith [hu i]
    · linarith
  rw [sum_add_distrib, ← sum_filter] at h₁
  simpa using h₁

end ThetaRatio
