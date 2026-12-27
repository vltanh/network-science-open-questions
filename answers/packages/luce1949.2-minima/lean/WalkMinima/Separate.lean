module

public import WalkMinima.Compare

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace WalkMinima

variable {V : Type} [Fintype V]

theorem mixed (G : SimpleGraph V) {m n : ℕ} (b : Budget G m) (p : Paired G)
    (pos : 0 < m) (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (i j : V) (ne : i ≠ j) (s : size G i + size G j < 4) :
    floorCount (Fintype.card V) m n + gap n < walks G n i j := by
  rcases order with big | ⟨rfl, big⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact large_mixed G b p pos fit odd big i j s
  · exact cube_mixed G b p big ne s

theorem exclude (G : SimpleGraph V) {m n : ℕ} (b : Budget G m) (bad : ¬ Paired G)
    (pos : 0 < m) (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) :
    ∃ i j, i ≠ j ∧ walks G n i j < floorCount (Fintype.card V) m n - gap n := by
  rcases order with big | ⟨rfl, big⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨i, j, ne, u⟩ := failed_row b fit big bad
    have h := (bracket V pos fit odd).1
    have e := gap_bound t (Fintype.card V) (by omega)
    exact ⟨i, j, ne, by omega⟩
  · obtain ⟨i, j, ne, u⟩ := cube_obstruction G b fit big bad
    exact ⟨i, j, ne, by norm_num [gap]; omega⟩

/-- Matching classes and strict exclusion of all other deletions. See `thm:separate`. -/
theorem separation (V : Type) [Fintype V] {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) : Separated V m n := by
  obtain ⟨U, i, j, _, _, _, h⟩ := floor_witness V pos fit odd
  refine ⟨h ▸ nonneg U n i j, ?_⟩
  intro G b
  constructor
  · intro p x y ne
    exact ⟨absent b p odd ne, fun a => distinct b p odd a, mixed G b p pos fit hn odd order x y ne⟩
  · exact fun bad => exclude G b bad pos fit hn odd order

theorem gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity

theorem near_forces {G : SimpleGraph V} {H : V → V → ℤ} {m n : ℕ} (sep : Separated V m n)
    (b : Budget G m) (h : Fits G n H)
    (lo : ∀ i j, i ≠ j → floorCount (Fintype.card V) m n - gap n ≤ H i j) : Paired G := by
  by_contra bad
  obtain ⟨i, j, ne, l⟩ := (sep.2 G b).2 bad
  exact l.not_ge ((lo i j ne).trans (h i j ne))

theorem permitted {G : SimpleGraph V} {H : V → V → ℤ} {m n : ℕ} (sep : Separated V m n)
    (b : Budget G m) (p : Paired G) (h : Fits G n H) :
    Allowed G H (floorCount (Fintype.card V) m n) := by
  intro i j ne miss
  exact (h i j ne).trans_eq (((sep.2 G b).1 p i j ne).1 miss)

theorem sufficient {G : SimpleGraph V} {H : V → V → ℤ} {m n : ℕ} (sep : Separated V m n)
    (b : Budget G m) (p : Paired G) (allow : Allowed G H (floorCount (Fintype.card V) m n))
    (hi : ∀ i j, i ≠ j → H i j ≤ floorCount (Fintype.card V) m n + gap n) :
    Fits G n H := by
  intro i j ne
  obtain ⟨miss, cross, low⟩ := (sep.2 G b).1 p i j ne
  by_cases e : G.Adj i j
  · apply le_trans (hi i j ne)
    by_cases s : size G i + size G j = 4
    · exact (cross e s).symm.le
    · exact (low (by have := p i; have := p j; omega)).le
  · exact (allow i j ne e).trans_eq (miss e).symm

theorem missing_pair {G : SimpleGraph V} {m : ℕ} (b : Budget G m)
    (pos : 0 < m) (p : Paired G) : ∃ i j, i ≠ j ∧ ¬ G.Adj i j := by
  have h := (count_ends p m).mp b
  obtain ⟨i, e⟩ := card_pos.mp (show 0 < #(ends G) by omega)
  obtain ⟨j, hj⟩ := neighbor (mem_ends.mp e).ge
  obtain ⟨ne, miss⟩ := mem_erase.mp hj
  exact ⟨i, j, ne.symm, (mem_part G i j).mp miss⟩

end WalkMinima
