module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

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
