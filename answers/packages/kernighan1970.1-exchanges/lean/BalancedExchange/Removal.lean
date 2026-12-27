module

public import BalancedExchange.Regions

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Nonempty B]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

/-- Removing a specified leaf loses one occurrence of a most frequent color.
    The original maximum pays for the removal and all side moves.
    See `lem:removal`. -/
theorem removal (lam : Hierarchy L) (good : Good L p T) (even : Equitable p T)
    (ut : u ∈ T) (hu : p u ≠ none) :
    ∃ i q, High p T i ∧ LocalTo p q T ∧ q u = none ∧ Same p q u ∧
      Good L q T ∧ Shift p q T (some i) none ∧ (edits p q : ℤ) ≤ tally p T i := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases eq : T = {u}
    · subst T
      obtain ⟨i, iu⟩ := Option.ne_none_iff_exists.mp hu
      have ui := iu.symm
      refine ⟨i, paint p u none, ?_, paint_local ut _, by simp [paint], ?_, ?_,
        painted ut ui, ?_⟩
      · intro j
        simp only [tally, count_sum, sum_singleton, tick, ui, ite_true]
        split_ifs <;> decide
      · intro x ne
        simp [paint, ne]
      · intro S hs sub
        by_cases hit : u ∈ S
        · rw [show S = {u} by grind]
          exact single_even _ _
        · exact equitable_congr (fun x hx => by simp [paint, show x ≠ u by grind])
            (good S hs sub)
      · have := paint_edits p u none
        simp only [tally, count_sum, sum_singleton, tick, ui, ite_true]
        omega
    obtain ⟨C, reg, uc, ct, parts⟩ := child lam ut eq
    obtain ⟨i, q, ci, loc, qu, same, ok, shift, cap⟩ :=
      ih C ct (good.sub ct.1) (reg.even good ct.1) uc
    by_cases high : High p T i
    · have loss := shift.enlarge loc ct.1
      exact ⟨i, q, high, loc.mono ct.1, qu, same,
        Good.extend parts ok good loc (loss.loss even high), loss, cap.trans (count_mono p _ ct.1)⟩
    obtain ⟨j, big⟩ := getHigh p T
    have lt : tally p T i < tally p T j :=
      lt_of_not_ge fun h => high fun t => (big t).trans h
    have sur : tally p (T \ C) i < tally p (T \ C) j := by
      have := ci j
      unfold tally at *
      rw [count_sub p _ ct.1, count_sub p (some j) ct.1] at lt
      omega
    obtain ⟨r, localR, quiet, evenR, pass, cost⟩ := repaint lam (good.sub sdiff_subset) sur
    have loss : Shift p (glue C q r) T (some j) none := by
      intro t
      rw [shift_sum ct.1 loc localR, shift t, pass t]
      omega
    refine ⟨j, glue C q r, big, glue_local ct.1 localR, by simp [glue, uc, qu],
      same.combine quiet, Good.complete parts ok evenR (loss.loss even big), loss, ?_⟩
    have := glue_edits p q r C
    have le := cap.trans (count_mono p _ ct.1)
    unfold tally at *
    omega

end BalancedExchange
