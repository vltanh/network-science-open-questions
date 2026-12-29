module

public import LateClique.Incidence

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d r e j J : ℕ} {E U : EdgeSet k} {p : Fin k × Fin k}


lemma outside_nonneg (j : ℕ) : 0 ≤ outsidePairs j := by
  by_cases hj : j = 0
  · simp [outsidePairs,hj]
  have h : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  unfold outsidePairs
  push_cast
  nlinarith

lemma outside_lower (hj : 1 ≤ j) : 1 ≤ outsidePairs j := by
  have h : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  unfold outsidePairs
  push_cast
  nlinarith

lemma pair_lower (E U : EdgeSet k) (j : ℕ) :
    outsidePairs j + 2 * (#(support U):ℝ) * j ≤ pairCount E U j :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma pair_pos (hj : 1 ≤ j) (E U : EdgeSet k) : 0 < pairCount E U j := by
  have h := outside_lower hj
  exact lt_of_lt_of_le (by positivity) (pair_lower E U j)

lemma pair_nonempty (he : Target d E) (hu : U ⊆ E) (hn : U.Nonempty) (j : ℕ) :
    0 < pairCount E U j := by
  have h : 0 < #(insidePairs E U) := card_pos.mpr (hn.mono (he.inside hu))
  have := outside_nonneg j
  unfold pairCount
  positivity

@[simp] lemma empty_tail (E : EdgeSet k) (j : ℕ) : tailProb E ∅ j = 1 := by
  rw [tailProb,dite_eq_right (by simp)]

lemma start_tail (E : EdgeSet k) (h : U.Nonempty) :
    tailProb E U 0 = (∑ p ∈ U, tailProb E (U.erase p) 0)/(#(insidePairs E U):ℝ) := by
  rw [tailProb,dite_eq_left h,sum_attach U (fun p => tailProb E (U.erase p) 0)]
  simp [pairCount,outsidePairs]

lemma step_tail (E U : EdgeSet k) (hj : 1 ≤ j) :
    tailProb E U j =
      (outsidePairs j * tailProb E U (j-1) + ∑ p ∈ U, tailProb E (U.erase p) j) /
        pairCount E U j := by
  by_cases h : U.Nonempty
  · rw [tailProb,dite_eq_left h,dite_eq_right (by omega : j ≠ 0),sum_attach U (fun p => tailProb E (U.erase p) j)]
  · rw [not_nonempty_iff_eq_empty.mp h]
    have : 0 < outsidePairs j := zero_lt_one.trans_le (outside_lower hj)
    simp [pairCount,insidePairs,support,star,this.ne']

lemma tail_pos (he : Target d E) (hu : U ⊆ E) (j : ℕ) :
    0 < tailProb E U j := by
  induction U using Finset.strongInductionOn generalizing j with
  | _ U ih =>
    by_cases hn : U.Nonempty
    · have hs (j : ℕ) : 0 < ∑ p ∈ U, tailProb E (U.erase p) j :=
        sum_pos (fun p hp => ih _ (erase_ssubset hp) ((erase_subset _ _).trans hu) j) hn
      induction j with
      | zero =>
        have h : 0 < #(insidePairs E U) := card_pos.mpr (hn.mono (he.inside hu))
        rw [start_tail E hn]
        exact div_pos (hs _) (by positivity)
      | succ j ihj =>
        rw [step_tail E U (Nat.succ_pos j), Nat.succ_sub_one]
        exact div_pos (add_pos_of_nonneg_of_pos
          (mul_nonneg (outside_nonneg _) ihj.le) (hs _)) (pair_pos (Nat.succ_pos j) _ _)
    rw [not_nonempty_iff_eq_empty.mp hn,empty_tail]
    exact zero_lt_one

lemma start_full (hu : U ⊆ fullSet k) : tailProb (fullSet k) U 0 = 1 := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hn : U.Nonempty
    · rw [start_tail _ hn,inside_full U hu]
      have hs (p) (hp : p ∈ U) : tailProb (fullSet k) (U.erase p) 0 = 1 :=
        ih _ (erase_ssubset hp) ((erase_subset _ _).trans hu)
      rw [sum_congr rfl hs]
      have hc := card_pos.mpr hn
      simp [hc.ne']
    rw [not_nonempty_iff_eq_empty.mp hn,empty_tail]

lemma allowance_eq (d J : ℕ) (E U : EdgeSet k) (j : ℕ) :
    allowance d J E U j = charge d E U j / j + factor d k J #U *
      ∑ p ∈ U, allowance d J E (U.erase p) j := by
  by_cases h : U.Nonempty
  · rw [allowance,dite_eq_left h,sum_attach U (fun p => allowance d J E (U.erase p) j)]
  rw [allowance,dite_eq_right h,not_nonempty_iff_eq_empty.mp h]
  simp

end LateClique
