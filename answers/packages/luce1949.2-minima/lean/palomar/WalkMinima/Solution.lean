module

public import WalkMinima.Frontier

public section
open Finset
open WalkMinima
open scoped Classical

namespace WalkMinimaChallenge

variable {V : Type} [Fintype V]

theorem feasible (U : SimpleGraph V) (H : ℕ → V → V → ℤ) :
    (∃ G : SimpleGraph V, G ≤ U ∧ ∀ n i j, H n i j ≤ walks G n i j) ↔
      ∀ n i j, H n i j ≤ walks U n i j := by
  exact WalkMinima.feasible U H

theorem capacity (n : ℕ) (i j : V) :
    (Fintype.card V : ℤ) * walks ⊤ n i j =
      ((Fintype.card V : ℤ) - 1) ^ n +
        ((if i = j then (Fintype.card V : ℤ) else 0) - 1) * (-1 : ℤ) ^ n := by
  exact WalkMinima.capacity n i j

theorem budget_iff (G : SimpleGraph V) (m : ℕ) :
    Budget G m ↔ total G = Fintype.card V + 2 * (m : ℤ) := by
  exact WalkMinima.budget_iff G m

theorem pairing (S : Finset V) (m : ℕ) :
    (∃ G : SimpleGraph V, Budget G m ∧ Paired G ∧ ends G = S) ↔ #S = 2 * m := by
  exact WalkMinima.pairing S m

theorem paired_walks (G : SimpleGraph V) {m : ℕ} (b : Budget G m) (p : Paired G)
    (t : ℕ) (i j : V) :
    walks G (t + 1) i j = base (Fintype.card V) (2 * m) (t + 1) (size G i) (size G j) +
      if G.Adj i j then 0 else (-1 : ℤ) ^ (t + 1) * size G i ^ t := by
  exact WalkMinima.paired_walks G b p t i j

theorem first_order (G : SimpleGraph V) (t : ℕ) (D : ℤ)
    (cap : ∀ i, size G i ≤ D) (avg : total G ≤ 2 * Fintype.card V) (i j : V) :
    let N : ℤ := Fintype.card V
    let a := N ^ (t + 2) - ((size G i + size G j) * N + (t + 1 : ℤ) * total G) * N ^ t
    a ≤ walks G (t + 3) i j ∧ walks G (t + 3) i j ≤
      a + (((t + 3 : ℤ) * (D + t)) * D) * N ^ t := by
  exact WalkMinima.first_order G t D cap avg i j

theorem cube_obstruction (G : SimpleGraph V) {m : ℕ} (b : Budget G m)
    (fit : 2 * m ≤ Fintype.card V) (order : 10 ≤ Fintype.card V) (bad : ¬ Paired G) :
    ∃ i j, i ≠ j ∧ walks G 3 i j ≤
      floorCount (Fintype.card V) m 3 - ((Fintype.card V : ℤ) - 5) := by
  exact WalkMinima.cube_obstruction G b fit order bad

theorem separation (V : Type) [Fintype V] {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) : Separated V m n := by
  exact WalkMinima.separation V pos fit hn odd order

theorem narrow (H : V → V → ℤ) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (width : Width H (gap n)) :
    (∃ G : SimpleGraph V, Budget G m ∧ Fits G n H) ↔
    ∃ G : SimpleGraph V, Budget G m ∧ Paired G ∧ Allowed G H (floorCount (Fintype.card V) m n) := by
  exact WalkMinima.narrow H pos fit hn odd order width

theorem encoding (C G : SimpleGraph V) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (b : Budget G m) :
    Fits G n (demands C m n) ↔ Paired G ∧ Free C (ends G) := by
  exact WalkMinima.encoding C G pos fit hn odd order b

theorem endpoint_sets (C : SimpleGraph V) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (S : Finset V) :
    (∃ G : SimpleGraph V, Budget G m ∧ Fits G n (demands C m n) ∧ ends G = S) ↔
      #S = 2 * m ∧ Free C S := by
  exact WalkMinima.endpoint_sets C pos fit hn odd order S

theorem middle (H : V → V → ℤ) (G : SimpleGraph V) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (b : Budget G m)
    (lo : ∀ i j, i ≠ j → floorCount (Fintype.card V) m n - gap n ≤ H i j)
    (hi : ∀ i j, i ≠ j → H i j ≤ floorCount (Fintype.card V) m n + gap n) :
    Fits G n H ↔ Paired G ∧ Allowed G H (floorCount (Fintype.card V) m n) := by
  exact WalkMinima.middle H G pos fit hn odd order b lo hi

theorem frontier (H : V → V → ℤ) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (width : Width H (gap n + 1)) :
    (∃ G : SimpleGraph V, Budget G m ∧ Fits G n H) ↔
    ∃ G : SimpleGraph V, Budget G m ∧ Paired G ∧ Allowed G H (floorCount (Fintype.card V) m n) ∧
      ∀ i ∈ ends G, ∀ j ∈ ends G, i ≠ j → H i j ≤ floorCount (Fintype.card V) m n + gap n := by
  exact WalkMinima.frontier H pos fit hn odd order width

end WalkMinimaChallenge
