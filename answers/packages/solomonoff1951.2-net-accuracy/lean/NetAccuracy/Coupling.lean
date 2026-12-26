module

public import NetAccuracy.Defs
import Mathlib.Tactic.Linarith

/-! Comparison on common tickets. Increasing the number of available vertices
enlarges all the discovered prefixes. -/

public section

namespace NetAccuracy

open Finset
open scoped BigOperators

variable {n m : ℕ}

lemma budget_mono (d : Fin (n+1) → ℕ) : Monotone (budget d) := by
  intro i j hij
  apply sum_le_sum
  intro k _
  split
  · rename_i hk
    simp [hk.trans_le hij]
  · exact Nat.zero_le _

lemma budget_le (d : Fin (n+1) → ℕ) (j : ℕ) : budget d j ≤ ∑ i, d i := by
  apply sum_le_sum
  intro i _
  split <;> simp

lemma visits_mono (g : ℕ → ℕ) (w : Tape n m) : Monotone (visits g w) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [visits]
  unfold step
  split_ifs <;> simp

lemma visits_le {g : ℕ → ℕ} (w : Tape n m) (hg : g n = 0) (t : ℕ) :
    visits g w t ≤ n := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    rw [visits]
    split
    · rcases ih.eq_or_lt with h | h
      · simp [h, step, hg]
      · unfold step
        split <;> omega
    · exact ih

lemma threshold_le (n k : ℕ) : small n k ≤ large n k := by
  unfold small large
  by_cases hk : n ≤ k
  · rw [Nat.sub_eq_zero_of_le (show n - 1 ≤ k by omega)]
    simp
  have hh : n - k = n - 1 - k + 1 := by omega
  rw [hh, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

lemma visits_compare (w : Tape n m) (t : ℕ) :
    visits (small n) w t ≤ visits (large n) w t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [visits, visits]
    split
    · rcases ih.eq_or_lt with h | h
      · rw [h]
        have := threshold_le n (visits (large n) w t)
        unfold step
        split_ifs <;> omega
      · unfold step
        split_ifs <;> omega
    · exact ih

lemma reached_mono (d : Fin (n+1) → ℕ) {x : ℕ → ℕ} (hx : Monotone x) :
    Monotone (reached d x) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => rw [reached, reached]; omega
  | succ i ih =>
    change 1 + x (budget d (reached d x i)) ≤ 1 + x (budget d (reached d x (i+1)))
    exact Nat.add_le_add_left (hx (budget_mono d ih)) _

lemma reached_compare (d : Fin (n+1) → ℕ) (w : Tape n m) (t : ℕ) :
    reached d (visits (small n) w) t ≤ reached d (visits (large n) w) t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [reached, reached]
    exact Nat.add_le_add_left ((visits_compare w _).trans
      (visits_mono _ _ (budget_mono d ih))) _

lemma expected_le (d : Fin (n+1) → ℕ) (t : ℕ) :
    expected (small n) d t ≤ mean d t := by
  apply expect_le_expect
  intro σ _
  apply expect_le_expect
  intro w _
  exact Nat.cast_le.mpr (reached_compare _ _ _)

variable [NeZero n]

private lemma strict_witness (d : Fin (n+1) → ℕ) (t : ℕ) (h0 : 0 < d 0)
    (hm : 0 < m) :
    ∃ w : Tape n m, reached d (visits (small n) w) (t+1) <
      reached d (visits (large n) w) (t+1) := by
  have hn : 0 < n := NeZero.pos n
  have h : small n 0 < large n 0 := by
    simp only [small, large, Nat.sub_zero, Nat.mul_add, Nat.mul_one]
    have h' : n*n = (n-1)*n + n := by rw [← Nat.succ_mul, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hn]
    omega
  have hw : large n 0 ≤ n*(n+1) := by simp [large, Nat.mul_add]
  let u : Fin (n*(n+1)) := ⟨small n 0, h.trans_le hw⟩
  let w : Tape n m := fun _ => u
  have hs (j : ℕ) : visits (small n) w j = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [visits, ih, step, w, u]
  have hl : visits (large n) w 1 = 1 := by simp [visits, step, w, u, hm, h]
  have hb : 1 ≤ budget d (reached d (visits (large n) w) t) := by
    have hr : 1 ≤ reached d (visits (large n) w) t :=
      reached_mono d (visits_mono _ _) (Nat.zero_le t)
    refine h0.trans_le ?_
    unfold budget
    apply le_trans _ (single_le_sum (f := fun i : Fin (n+1) =>
      if i.val < reached d (visits (large n) w) t then d i else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ 0))
    simp [show 0 < reached d (visits (large n) w) t from hr]
  refine ⟨w, ?_⟩
  have := visits_mono (large n) w hb
  rw [hl] at this
  rw [reached, reached, hs]
  omega

/-- Increasing the population strictly increases the mean at positive depths. -/
theorem deletion_strict (d : Fin (n+1) → ℕ) (t : ℕ) (hd : 0 < ∑ i, d i) :
    expected (small n) d (t+1) < mean d (t+1) := by
  apply expect_lt_expect
  · intro σ _
    apply expect_le_expect
    intro w _
    exact Nat.cast_le.mpr (reached_compare _ _ _)
  have aux : ∃ i, 0 < d i := by
    by_contra! h
    have he : ∀ i, d i = 0 := fun i => Nat.eq_zero_of_le_zero (h i)
    simp [he] at hd
  obtain ⟨i, hi⟩ := aux
  let σ : Equiv.Perm (Fin (n+1)) := Equiv.swap 0 i
  refine ⟨σ, mem_univ _, ?_⟩
  apply expect_lt_expect
  · intro w _
    exact Nat.cast_le.mpr (reached_compare _ _ _)
  obtain ⟨w, hw⟩ := strict_witness (d ∘ σ) t (by simpa [σ] using hi) hd
  exact ⟨w, mem_univ _, Nat.cast_lt.mpr hw⟩

end NetAccuracy
