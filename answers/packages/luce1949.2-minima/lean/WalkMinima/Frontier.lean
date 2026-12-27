module

public import WalkMinima.Dichotomy

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace WalkMinima

variable {V : Type} [Fintype V]

/-- The first larger spread permits conflicts between pairs of matched vertices. See `thm:frontier`. -/
theorem frontier (H : V → V → ℤ) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (width : Width H (gap n + 1)) :
    (∃ G : SimpleGraph V, Budget G m ∧ Fits G n H) ↔
    ∃ G : SimpleGraph V, Budget G m ∧ Paired G ∧ Allowed G H (floorCount (Fintype.card V) m n) ∧
      ∀ i ∈ ends G, ∀ j ∈ ends G, i ≠ j → H i j ≤ floorCount (Fintype.card V) m n + gap n := by
  have sep := separation V pos fit hn odd order
  have g := gap_pos n
  constructor
  · rintro ⟨G, b, h⟩
    by_cases p : Paired G
    · refine ⟨G, b, p, permitted sep b p h, ?_⟩
      intro i hi j hj ne
      have s : size G i + size G j = 4 := by rw [mem_ends.mp hi, mem_ends.mp hj]; decide
      obtain ⟨miss, cross, _⟩ := (sep.2 G b).1 p i j ne
      apply (h i j ne).trans
      by_cases a : G.Adj i j
      · exact (cross a s).le
      · rw [miss a]
        omega
    obtain ⟨i, j, ne, l⟩ := (sep.2 G b).2 p
    obtain ⟨U, a, q⟩ := reference V fit
    have small (x y : V) (xy : x ≠ y) : H x y ≤ floorCount (Fintype.card V) m n := by
      have := width x y xy i j ne
      have := h i j ne
      omega
    exact ⟨U, a, q, fun x y xy _ => small x y xy, fun x _ y _ xy => by
      have := small x y xy
      omega⟩
  · rintro ⟨G, b, p, a, c⟩
    obtain ⟨x, y, xy, miss⟩ := missing_pair b pos p
    refine ⟨G, b, ?_⟩
    intro i j ne
    obtain ⟨abs, cross, low⟩ := (sep.2 G b).1 p i j ne
    by_cases e : G.Adj i j
    · have := p i
      have := p j
      by_cases s : size G i + size G j = 4
      · rw [cross e s]
        exact c i (mem_ends.mpr (by omega)) j (mem_ends.mpr (by omega)) ne
      · have := low (by omega)
        have := width i j ne x y xy
        have := a x y xy miss
        omega
    · exact (a i j ne e).trans_eq (abs e).symm

end WalkMinima
