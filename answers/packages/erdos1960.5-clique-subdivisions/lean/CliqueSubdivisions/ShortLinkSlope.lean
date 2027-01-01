module

public import CliqueSubdivisions.ShortLinkPool

@[expose] public section

namespace CliqueSubdivisions.Short

open Finset Arms
open scoped BigOperators Classical

noncomputable section

variable {I : Type} [DecidableEq I]
variable {τ : I → I} {Z Y C R X : Finset I} {N b J t : ℕ} {i : I}

def allowance (Y C : Finset I) (u : ℝ) (t : ℕ) (j : I) : ℝ :=
  1 - (if j ∈ Y then 1 else 0) - (if j ∈ C then 1 else 0) * (t*u)

lemma allowance_sum (S : Finset I) (hY : Y ⊆ S) (hC : C ⊆ S) (u : ℝ) (t : ℕ) :
    (∑ j ∈ S, allowance Y C u t j) = (S.card:ℝ) - Y.card - C.card * (t*u) := by
  unfold allowance
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul,mul_one,
    sum_boole (fun j => j ∈ Y),sum_boole (fun j => j ∈ C),filter_mem_eq_inter,
    filter_mem_eq_inter,inter_eq_right.mpr hY,inter_eq_right.mpr hC]

lemma Pool.step_cost (h : Pool τ Z Y C R X N J) (hi : Current i Y C R X)
    (ht : t+1 ≤ J) :
    ((R.erase i).card:ℝ) + ((R.erase i).card - (C.card:ℝ))*t ≤ 8*N := by
  have h₀ : C.card ≤ (R.erase i).card := card_le_card (h.clean_remaining hi)
  have h₁ : (R.erase i).card ≤ R.card := card_erase_le
  have h₂ := h₁.trans h.volume
  have h₃ : ((R.erase i).card - C.card)*t ≤ N :=
    (Nat.mul_le_mul (Nat.sub_le_sub_right h₁ _) (by omega : t ≤ J)).trans h.loss
  have h₄ : ((R.erase i).card:ℝ) + ((R.erase i).card - C.card : ℕ)*t ≤ 8*N := by
    exact_mod_cast (show (R.erase i).card + ((R.erase i).card - C.card)*t ≤ 8*N by omega)
  rwa [Nat.cast_sub h₀] at h₄

lemma Pool.allowance_bound (h : Pool τ Z Y C R X N J) (hi : Current i Y C R X)
    (ht : t+1 ≤ J) (hn : 0 < N) (hy : b ≤ Y.card) :
    (∑ j ∈ R.erase i, allowance Y C ((b:ℝ)/(8*N)) t j) ≤
      ((R.erase i).card:ℝ) * (1 - (t+1:ℝ) * (b / (8*N))) := by
  rw [allowance_sum _ (h.target_remaining hi) (h.clean_remaining hi)]
  have he : (((R.erase i).card:ℝ) + ((R.erase i).card - (C.card:ℝ))*t) * (b / (8*N:ℝ)) ≤
      Y.card := by
    refine (mul_le_mul_of_nonneg_right (h.step_cost hi ht) (by positivity)).trans ?_
    rw [mul_div_cancel₀ _ (by positivity)]
    exact Nat.cast_le.mpr hy
  linarith only [he]

end

end CliqueSubdivisions.Short
