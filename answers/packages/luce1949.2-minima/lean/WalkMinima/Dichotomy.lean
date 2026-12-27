module

public import WalkMinima.Separate

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace WalkMinima

variable {V : Type} [Fintype V]

/-- Exact description of all solutions in the central interval. See `thm:middle`. -/
theorem middle (H : V → V → ℤ) (G : SimpleGraph V) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (b : Budget G m)
    (lo : ∀ i j, i ≠ j → floorCount (Fintype.card V) m n - gap n ≤ H i j)
    (hi : ∀ i j, i ≠ j → H i j ≤ floorCount (Fintype.card V) m n + gap n) :
    Fits G n H ↔ Paired G ∧ Allowed G H (floorCount (Fintype.card V) m n) := by
  have sep := separation V pos fit hn odd order
  constructor
  · intro h
    have p := near_forces sep b h lo
    exact ⟨p, permitted sep b p h⟩
  · exact fun ⟨p, a⟩ => sufficient sep b p a hi

/-- A size-m matching decides feasibility at bounded spread. See `thm:narrow`. -/
theorem narrow (H : V → V → ℤ) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (width : Width H (gap n)) :
    (∃ G : SimpleGraph V, Budget G m ∧ Fits G n H) ↔
    ∃ G : SimpleGraph V, Budget G m ∧ Paired G ∧ Allowed G H (floorCount (Fintype.card V) m n) := by
  have sep := separation V pos fit hn odd order
  constructor
  · rintro ⟨G, b, h⟩
    by_cases p : Paired G
    · exact ⟨G, b, p, permitted sep b p h⟩
    obtain ⟨i, j, ne, l⟩ := (sep.2 G b).2 p
    obtain ⟨U, a, q⟩ := reference V fit
    refine ⟨U, a, q, ?_⟩
    intro x y xy _
    have := width x y xy i j ne
    have := h i j ne
    omega
  · rintro ⟨G, b, p, a⟩
    obtain ⟨i, j, ne, miss⟩ := missing_pair b pos p
    refine ⟨G, b, sufficient sep b p a ?_⟩
    intro x y xy
    exact (width x y xy i j ne).trans (add_le_add_left (a i j ne miss) _)

/-- Exact feasibility on the demands of a conflict graph. See `thm:encoding`. -/
theorem encoding (C G : SimpleGraph V) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (b : Budget G m) :
    Fits G n (demands C m n) ↔ Paired G ∧ Free C (ends G) := by
  have sep := separation V pos fit hn odd order
  have g := gap_pos n
  constructor
  · intro h
    have p : Paired G := by
      apply near_forces sep b h
      intro i j _
      rw [demands]
      split <;> omega
    refine ⟨p, ?_⟩
    intro i hi j hj conflict
    have ne := conflict.ne
    have s : size G i + size G j = 4 := by rw [mem_ends.mp hi, mem_ends.mp hj]; decide
    obtain ⟨miss, cross, _⟩ := (sep.2 G b).1 p i j ne
    have d := h i j ne
    rw [demands, ite_eq_left conflict] at d
    by_cases a : G.Adj i j
    · rw [cross a s] at d
      omega
    · rw [miss a] at d
      omega
  · rintro ⟨p, f⟩ i j ne
    obtain ⟨miss, cross, low⟩ := (sep.2 G b).1 p i j ne
    have si := p i
    have sj := p j
    by_cases s : size G i + size G j = 4
    · have e := f i (mem_ends.mpr (by omega)) j (mem_ends.mpr (by omega))
      rw [demands, ite_eq_right e, add_zero]
      by_cases a : G.Adj i j
      · rw [cross a s]
        omega
      · exact (miss a).symm.le
    · have := low (by omega)
      rw [demands]
      split <;> omega

/-- The achievable endpoint sets are exactly the independent sets of size 2m. See `cor:endpoints`. -/
theorem endpoint_sets (C : SimpleGraph V) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (S : Finset V) :
    (∃ G : SimpleGraph V, Budget G m ∧ Fits G n (demands C m n) ∧ ends G = S) ↔
      #S = 2 * m ∧ Free C S := by
  constructor
  · rintro ⟨G, b, h, rfl⟩
    obtain ⟨p, f⟩ := (encoding C G pos fit hn odd order b).mp h
    exact ⟨(count_ends p m).mp b, f⟩
  · rintro ⟨s, f⟩
    obtain ⟨G, b, p, e⟩ := (pairing S m).mpr s
    exact ⟨G, b, (encoding C G pos fit hn odd order b).mpr ⟨p, by rw [e]; exact f⟩, e⟩

end WalkMinima
