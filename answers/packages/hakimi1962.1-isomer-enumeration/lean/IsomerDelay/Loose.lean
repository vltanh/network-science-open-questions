module

public import IsomerDelay.Cuts

public section

open Finset

namespace IsomerDelay

variable {V : Type*} {X Y Z F R S : Graph V} {a b c d : V}

variable [Fintype V] [DecidableEq V]

theorem peel (v : Valid F) (h : 0 < mass F) :
    ∃ a b T, a ≠ b ∧ Valid T ∧ F = T + edge a b := by
  obtain ⟨a, b, hp⟩ := exists_pair h
  exact ⟨a, b, F - edge a b, v.ne hp, v.sub (edge_ok (v.ne hp)), (sub_add (edge_le v hp)).symm⟩

/-- A graph with excess closed cuts has a free edge whose deletion preserves every connection. -/
theorem loose (f : Valid F) (y : Valid Y) (m : mass F = mass Y)
    (gap : (cuts (X + Y)).card < (cuts (X + F)).card) :
    ∃ a b T, a ≠ b ∧ Valid T ∧ F = T + edge a b ∧
      ∀ s, Closed (X + T) s → s a = s b := by
  induction w : mass F using Nat.strong_induction_on generalizing F Y with
  | ind n ih =>
    by_cases hn : n = 0
    · have ef := no_edges (w.trans hn)
      have ey := no_edges (m.symm.trans (w.trans hn))
      rw [ef, ey] at gap
      exact False.elim (lt_irrefl _ gap)
    obtain ⟨a, b, T, h, vt, rfl⟩ := peel f (by omega)
    obtain ⟨u, v, U, _, vu, rfl⟩ := peel y (by omega)
    by_cases g : ∀ s, Closed (X + T) s → s a = s b
    · exact ⟨a, b, T, h, vt, rfl, g⟩
    push Not at g
    obtain ⟨s, hs, ne⟩ := g
    have count := cut_step (X+U) u v
    have split := cut_half hs ne
    rw [← add_assoc, ← add_assoc] at gap
    simp only [mass_add, edge_mass] at m w
    obtain ⟨c, d, Z, cd, vz, he, hz⟩ := ih (mass T) (by omega) vt vu (by omega) (by omega) rfl
    refine ⟨c, d, Z + edge a b, cd, vz.add (edge_ok h), by rw [he, swap_end], ?_⟩
    intro t ht
    rw [← add_assoc] at ht
    exact hz t (closed_add.mp ht).1

theorem cut_budget (X : Graph V) (f : Valid F) {k : ℕ} (bound : mass F ≤ 2*k) :
    (cuts X).card ≤ 2^k * (cuts (X + F)).card := by
  induction k generalizing F with
  | zero =>
    simp only [Nat.mul_zero, nonpos_iff_eq_zero] at bound
    simp [no_edges bound]
  | succ k ih =>
    by_cases h : mass F = 0
    · simp only [no_edges h, add_zero]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    obtain ⟨a, b, T, _, vt, rfl⟩ := peel f (by omega)
    simp only [mass_add, edge_mass] at bound
    specialize ih vt (by omega)
    rw [← add_assoc, pow_succ, mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (cut_step _ _ _))

omit [Fintype V] [DecidableEq V] in
theorem crossing (h : Connected (X + Y)) {s : V → Bool} (hs : Closed X s)
    (ne : s a ≠ s b) (v : Valid Y) : ∃ c d, s c ≠ s a ∧ 0 < Y c d := by
  by_contra! contra
  have closed : Closed Y s := by
    intro i j hp
    have ea : s i = s a := by
      by_contra hn
      exact (not_lt.mpr (contra i j hn)) hp
    have eb : s j = s a := by
      by_contra hn
      exact (not_lt.mpr (contra j i hn)) ((v.symm i j) ▸ hp)
    exact ea.trans eb.symm
  exact ne (h s (closed_add.mpr ⟨hs, closed⟩) a b)

end IsomerDelay
