module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Realizing lower bounds on walk counts

An allowed graph witnesses feasibility exactly when any subgraph does.
For odd length n at least three and a budget of m missing edges with
1 ≤ m ≤ N/2, the spread among ordered off-diagonal demands determines
a threshold. For N ≥ 3n²+5, or n = 3 and N ≥ 10, spread at most 2^(n−1)
admits a matching criterion. At spread 2^(n−1)+1 the matched vertices
can encode the independent sets of size 2m of any conflict graph.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace WalkMinima

variable {V : Type} [Fintype V]

/-- Entry of the integer adjacency power, including repeated vertices. -/
def walks (G : SimpleGraph V) (n : ℕ) (i j : V) : ℤ :=
  (G.adjMatrix ℤ ^ n) i j

/-- Forbidden next vertices, including the current vertex. -/
def part (G : SimpleGraph V) (i : V) : Finset V :=
  univ.filter (fun j => ¬ G.Adj i j)

/-- Size of a forbidden set. -/
def size (G : SimpleGraph V) (i : V) : ℤ := #(part G i)

/-- Total number of forbidden ordered steps. -/
def total (G : SimpleGraph V) : ℤ := ∑ i, size G i

/-- Exactly m unordered pairs are absent. -/
def Budget (G : SimpleGraph V) (m : ℕ) : Prop :=
  #(Gᶜ.edgeFinset) = m

/-- Each vertex misses at most one other vertex. -/
def Paired (G : SimpleGraph V) : Prop := ∀ i, size G i ≤ 2

/-- Endpoints of the deleted matching for a paired graph. -/
def ends (G : SimpleGraph V) : Finset V :=
  univ.filter (fun i => size G i = 2)

/-- Each off-diagonal demand is a lower bound. -/
def Fits (G : SimpleGraph V) (n : ℕ) (H : V → V → ℤ) : Prop :=
  ∀ i j, i ≠ j → H i j ≤ walks G n i j

/-- Maximum allowed spread among off-diagonal demands. -/
def Width (H : V → V → ℤ) (w : ℤ) : Prop :=
  ∀ i j, i ≠ j → ∀ x y, x ≠ y → H i j ≤ H x y + w

/-- Background term between parts of sizes p and q.
N is the order and r is the number of matched vertices. -/
def base (N r : ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, _, _ => 0
  | t + 1, p, q => (N - r) * base N r t 1 q + r * base N r t 2 q -
      p * base N r t p q + (-1 : ℤ) ^ t * q ^ t

/-- Difference between the two counts at matched endpoints for odd n. -/
def gap (n : ℕ) : ℤ := 2 ^ (n - 1)

/-- Odd walk count across an absent pair of a deleted matching. -/
def floorCount (N m n : ℕ) : ℤ := base N (2 * m) n 2 2 - gap n

/-- An absent pair must be permitted in both orders. -/
def Allowed (G : SimpleGraph V) (H : V → V → ℤ) (f : ℤ) : Prop :=
  ∀ i j, i ≠ j → ¬ G.Adj i j → H i j ≤ f

/-- A set with no internal edge of the conflict graph. -/
def Free (C : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ¬ C.Adj i j

/-- The demand on a conflict is one past the count between different matched pairs. -/
def demands (C : SimpleGraph V) (m n : ℕ) (i j : V) : ℤ :=
  floorCount (Fintype.card V) m n + if C.Adj i j then gap n + 1 else 0

/-- Scale on which the spread criterion applies. -/
def Large (N n : ℕ) : Prop := 3 * n ^ 2 + 5 ≤ N ∨ (n = 3 ∧ 10 ≤ N)

/-- Separation of the matched and unmatched cases, with an exclusion
margin for any deletion containing incident edges. -/
def Separated (V : Type) [Fintype V] (m n : ℕ) : Prop :=
  let f := floorCount (Fintype.card V) m n
  0 ≤ f ∧ ∀ G : SimpleGraph V, Budget G m →
    (Paired G → ∀ i j, i ≠ j →
      (¬ G.Adj i j → walks G n i j = f) ∧
      (G.Adj i j → size G i + size G j = 4 → walks G n i j = f + gap n) ∧
      (size G i + size G j < 4 → f + gap n < walks G n i j)) ∧
    (¬ Paired G → ∃ i j, i ≠ j ∧ walks G n i j < f - gap n)

end WalkMinima
-- END SHARED DEFINITIONS

open WalkMinima
open scoped Classical

namespace WalkMinimaChallenge

variable {V : Type} [Fintype V]

theorem feasible (U : SimpleGraph V) (H : ℕ → V → V → ℤ) :
    (∃ G : SimpleGraph V, G ≤ U ∧ ∀ n i j, H n i j ≤ walks G n i j) ↔
      ∀ n i j, H n i j ≤ walks U n i j := by sorry

theorem capacity (n : ℕ) (i j : V) :
    (Fintype.card V : ℤ) * walks ⊤ n i j =
      ((Fintype.card V : ℤ) - 1) ^ n +
        ((if i = j then (Fintype.card V : ℤ) else 0) - 1) * (-1 : ℤ) ^ n := by sorry

theorem budget_iff (G : SimpleGraph V) (m : ℕ) :
    Budget G m ↔ total G = Fintype.card V + 2 * (m : ℤ) := by sorry

theorem pairing (S : Finset V) (m : ℕ) :
    (∃ G : SimpleGraph V, Budget G m ∧ Paired G ∧ ends G = S) ↔ #S = 2 * m := by sorry

theorem paired_walks (G : SimpleGraph V) {m : ℕ} (b : Budget G m) (p : Paired G)
    (t : ℕ) (i j : V) :
    walks G (t + 1) i j = base (Fintype.card V) (2 * m) (t + 1) (size G i) (size G j) +
      if G.Adj i j then 0 else (-1 : ℤ) ^ (t + 1) * size G i ^ t := by sorry

theorem first_order (G : SimpleGraph V) (t : ℕ) (D : ℤ)
    (cap : ∀ i, size G i ≤ D) (avg : total G ≤ 2 * Fintype.card V) (i j : V) :
    let N : ℤ := Fintype.card V
    let a := N ^ (t + 2) - ((size G i + size G j) * N + (t + 1 : ℤ) * total G) * N ^ t
    a ≤ walks G (t + 3) i j ∧ walks G (t + 3) i j ≤
      a + (((t + 3 : ℤ) * (D + t)) * D) * N ^ t := by sorry

theorem cube_obstruction (G : SimpleGraph V) {m : ℕ} (b : Budget G m)
    (fit : 2 * m ≤ Fintype.card V) (order : 10 ≤ Fintype.card V) (bad : ¬ Paired G) :
    ∃ i j, i ≠ j ∧ walks G 3 i j ≤
      floorCount (Fintype.card V) m 3 - ((Fintype.card V : ℤ) - 5) := by sorry

theorem separation (V : Type) [Fintype V] {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) : Separated V m n := by sorry

theorem narrow (H : V → V → ℤ) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (width : Width H (gap n)) :
    (∃ G : SimpleGraph V, Budget G m ∧ Fits G n H) ↔
    ∃ G : SimpleGraph V, Budget G m ∧ Paired G ∧ Allowed G H (floorCount (Fintype.card V) m n) := by sorry

theorem encoding (C G : SimpleGraph V) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (b : Budget G m) :
    Fits G n (demands C m n) ↔ Paired G ∧ Free C (ends G) := by sorry

theorem endpoint_sets (C : SimpleGraph V) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (S : Finset V) :
    (∃ G : SimpleGraph V, Budget G m ∧ Fits G n (demands C m n) ∧ ends G = S) ↔
      #S = 2 * m ∧ Free C S := by sorry

theorem middle (H : V → V → ℤ) (G : SimpleGraph V) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (b : Budget G m)
    (lo : ∀ i j, i ≠ j → floorCount (Fintype.card V) m n - gap n ≤ H i j)
    (hi : ∀ i j, i ≠ j → H i j ≤ floorCount (Fintype.card V) m n + gap n) :
    Fits G n H ↔ Paired G ∧ Allowed G H (floorCount (Fintype.card V) m n) := by sorry

theorem frontier (H : V → V → ℤ) {m n : ℕ} (pos : 0 < m)
    (fit : 2 * m ≤ Fintype.card V) (hn : 3 ≤ n) (odd : Odd n)
    (order : Large (Fintype.card V) n) (width : Width H (gap n + 1)) :
    (∃ G : SimpleGraph V, Budget G m ∧ Fits G n H) ↔
    ∃ G : SimpleGraph V, Budget G m ∧ Paired G ∧ Allowed G H (floorCount (Fintype.card V) m n) ∧
      ∀ i ∈ ends G, ∀ j ∈ ends G, i ≠ j → H i j ≤ floorCount (Fintype.card V) m n + gap n := by sorry

end WalkMinimaChallenge
