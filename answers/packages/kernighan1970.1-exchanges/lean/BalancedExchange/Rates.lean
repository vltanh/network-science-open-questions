module

public import BalancedExchange.Marginal

@[expose] public section
open Finset
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Nonempty B]
  {p q r : V → Option B} {A S T C X Y Z U W : Finset V} {i j : B} {u v : V}
  {L : Finset (Finset V)} {n : ℕ}

theorem single_price (even : Equitable q S) (p : V → Option B) (i : B) :
    let d := blank p S - blank q S;
    -2*tally p S i*d - d^2 + (blank p S^2 - blank q S^2) ≤ value p S - value q S := by
  let d := blank p S - blank q S
  have a := count_total p S
  have b := count_total q S
  have same : (∑ t, tally q S t) = ∑ t, change (tally p S) i d t := by
    rw [change_sum]
    unfold d
    omega
  have le := equi_min even same
  rw [change_square] at le
  dsimp only [value, d] at *
  linarith

/-- Each equitable unit change attains the appropriate one-sided
    supporting price of the cluster cost. See `lem:rate`. -/
theorem rate_exact (old : Equitable p S) (even : Equitable q S)
    (lo : Low p S i) (hi : High p S j)
    (small : -1 ≤ blank p S - blank q S) (big : blank p S - blank q S ≤ 1) :
    value p S - value q S =
      rate (blank p S) (tally p S i) (tally p S j) (blank p S - blank q S) := by
  refine le_antisymm (rate_bound old lo hi q) ?_
  rcases (show blank p S = blank q S - 1 ∨ blank p S = blank q S ∨
      blank p S = blank q S + 1 by omega) with h | h | h
  · have le := single_price even p j
    rw [rate, ite_eq_right (by omega), h]
    rw [h] at le
    linarith
  · have le := single_price even p i
    rw [rate, ite_eq_left (by omega), h]
    rw [h] at le
    linarith
  · have le := single_price even p i
    rw [rate, ite_eq_left (by omega), h]
    rw [h] at le
    linarith

omit [Fintype B] [Nonempty B] in
theorem Trade.diff (hu : p u = none) (hv : p v ≠ none) (tr : Trade p q u v) (S : Finset V) :
    blank p S - blank q S = step u v S := by
  have mem := in_block.mpr hu
  have away : v ∉ block p none := by simp [in_block, hv]
  unfold blank countAt step
  rw [tr]
  by_cases hit : v ∈ S
  · rw [show S ∩ insert v ((block p none).erase u) =
       insert v (S ∩ (block p none).erase u) by ext; grind,
      card_insert_of_notMem (by grind), Nat.cast_add, erase_count S mem, ite_eq_left hit]
    omega
  · rw [show S ∩ insert v ((block p none).erase u) =
       S ∩ (block p none).erase u by ext; grind, erase_count S mem, ite_eq_right hit]
    omega

theorem rate_step (x l h : ℤ) {d t : ℤ} (ok : Between d t) :
    rate x l h d - rate x l h (d-t) = rate x l h t := by
  unfold rate
  unfold Between at ok
  by_cases z : t = 0
  · simp [z]
  by_cases eq : d = t
  · simp [eq]
  split_ifs <;> first | omega | ring

end BalancedExchange
