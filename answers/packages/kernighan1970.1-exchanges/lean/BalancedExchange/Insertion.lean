module

public import BalancedExchange.Removal

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Nonempty B]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

/-- A specified blank leaf can supply any least frequent color.
    Each side move is charged to a strict increase of the minimum.
    See `lem:insertion`. -/
theorem insertion (lam : Hierarchy L) (good : Good L p T) (even : Equitable p T)
    (ut : u ∈ T) (hu : p u = none) (small : Low p T i) :
    ∃ q, LocalTo p q T ∧ q u ≠ none ∧ Same p q u ∧ Good L q T ∧
      Shift p q T none (some i) ∧ (edits p q : ℤ) ≤ tally p T i + 1 := by
  induction T using Finset.strongInductionOn generalizing i with
  | _ T ih =>
    by_cases eq : T = {u}
    · subst T
      refine ⟨paint p u (some i), paint_local ut _, by simp [paint], ?_, ?_,
        painted ut hu, ?_⟩
      · intro x ne
        simp [paint, ne]
      · intro S hs sub
        by_cases hit : u ∈ S
        · rw [show S = {u} by grind]
          exact single_even _ _
        · exact equitable_congr (fun x hx => by simp [paint, show x ≠ u by grind])
            (good S hs sub)
      · have := paint_edits p u (some i)
        unfold tally countAt
        omega
    obtain ⟨C, reg, uc, ct, parts⟩ := child lam ut eq
    by_cases low : Low p C i
    · obtain ⟨q, loc, qu, same, ok, shift, cap⟩ :=
        ih C ct (good.sub ct.1) (reg.even good ct.1) uc low
      have gain := shift.enlarge loc ct.1
      exact ⟨q, loc.mono ct.1, qu, same,
        Good.extend parts ok good loc (gain.gain even small), gain,
        cap.trans (add_le_add_left (count_mono p _ ct.1) _)⟩
    obtain ⟨j, cj⟩ := getLow p C
    obtain ⟨q, loc, qu, same, ok, shift, cap⟩ :=
      ih C ct (good.sub ct.1) (reg.even good ct.1) uc cj
    have lt : tally p C j < tally p C i :=
      lt_of_not_ge fun h => low fun t => h.trans (cj t)
    have sur : tally p (T \ C) i < tally p (T \ C) j := by
      have le := small j
      unfold tally at *
      rw [count_sub p _ ct.1, count_sub p (some j) ct.1] at le
      omega
    obtain ⟨r, localR, quiet, evenR, pass, cost⟩ := repaint lam (good.sub sdiff_subset) sur
    have gain : Shift p (glue C q r) T none (some i) := by
      intro t
      rw [shift_sum ct.1 loc localR, shift t, pass t]
      omega
    refine ⟨glue C q r, glue_local ct.1 localR, by simp [glue, uc, qu], same.combine quiet,
      Good.complete parts ok evenR (gain.gain even small), gain, ?_⟩
    have := glue_edits p q r C
    have le := lt.trans_le (count_mono p _ ct.1)
    unfold tally at *
    omega

end BalancedExchange
