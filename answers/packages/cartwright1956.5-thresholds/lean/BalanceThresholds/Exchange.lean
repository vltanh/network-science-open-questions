module

public import BalanceThresholds.Repairs

@[expose] public section
open Finset

namespace BalanceThresholds

variable {E X : Type} [DecidableEq E] {keep : X → Finset E} {k : ℕ}
  {A B S J : Finset E}

/-- Insert missing elements of a maximal feasible set until all remaining
    elements belong to it. Each insertion discards at most k other elements.
    See `lem:difference`. -/
theorem difference_bound (h : Extendible keep k) (mx : MaxOn keep S J)
    (sub : B ⊆ S) (hb : Fits keep B) : #(B \ J) ≤ k * #(J \ B) := by
  induction hn : #(J \ B) using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    by_cases inc : J ⊆ B
    · rw [sdiff_eq_empty_iff_subset.mpr (mx.forces sub hb inc), card_empty]
      exact Nat.zero_le _
    obtain ⟨e, ej, eb⟩ := not_subset.mp inc
    have ej' : e ∈ J \ B := by grind
    obtain ⟨D, ds, dk, hf⟩ := h (B ∩ J) B e inter_subset_left hb eb
      (mx.2.1.mono (by grind))
    let T := insert e (B \ D)
    have js := mx.1
    have ts : T ⊆ S := by unfold T; grind
    have dec : #(J \ T) < n := by
      rw [← hn]
      apply card_lt_card
      change J \ insert e (B \ D) ⊂ J \ B
      exact ⟨by grind, fun hs => by have := hs ej'; grind⟩
    have bound := ih _ dec ts hf rfl
    have cover : B \ J ⊆ (T \ J) ∪ D := by unfold T; grind
    calc
      _ ≤ #(T \ J) + #D := (card_le_card cover).trans (card_union_le _ _)
      _ ≤ k * #(J \ T) + k := Nat.add_le_add bound dk
      _ = k * (#(J \ T) + 1) := (Nat.mul_succ _ _).symm
      _ ≤ k * n := Nat.mul_le_mul_left k dec

/-- Counting the constraints missed by both sets gives the rejection bound.
    See `cor:rejection`. -/
theorem rejection_bound (hk : 1 ≤ k) (h : Extendible keep k) (mx : MaxOn keep S J)
    (sub : B ⊆ S) (hb : Fits keep B) : #(S \ J) ≤ k * #(S \ B) := by
  have disj : Disjoint (J \ B) (S \ (J ∪ B)) := by rw [disjoint_left]; grind
  have partition : S \ B = (J \ B) ∪ (S \ (J ∪ B)) := by have := mx.1; ext; grind
  have cover : S \ J ⊆ (B \ J) ∪ (S \ (J ∪ B)) := by grind
  rw [partition, card_union_of_disjoint disj, Nat.mul_add]
  refine ((card_le_card cover).trans (card_union_le _ _)).trans
    (Nat.add_le_add (difference_bound h mx sub hb) ?_)
  exact Nat.le_mul_of_pos_left _ hk

end BalanceThresholds
