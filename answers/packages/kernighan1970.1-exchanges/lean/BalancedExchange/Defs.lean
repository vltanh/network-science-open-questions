module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset

-- BEGIN SHARED DEFINITIONS
namespace BalancedExchange

variable {V B : Type} [DecidableEq V] [DecidableEq B]

/-- Members assigned to a label. -/
def block [Fintype V] (p : V → B) (i : B) : Finset V :=
  univ.filter fun u => p u = i

/-- Equal block cardinalities. -/
def Balanced [Fintype V] (p : V → B) (n : ℕ) : Prop :=
  ∀ i, #(block p i) = n

/-- A swap of two labels, leaving every other vertex fixed. -/
def exchange (p : V → B) (u v t : V) : B :=
  if t = u then p v else if t = v then p u else p t

/-- External cost with ordered pairs. -/
def cut [Fintype V] (w : V → V → ℝ) (p : V → B) : ℝ :=
  ∑ u, ∑ v, if p u = p v then 0 else w u v

/-- A hierarchy of sets, allowing disjoint branches. -/
def Hierarchy (L : Finset (Finset V)) : Prop :=
  ∀ S ∈ L, ∀ T ∈ L, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T

/-- Off-diagonal costs agree with a sum of offsets minus penalties for
    membership in common clusters. -/
def Represents (w : V → V → ℝ) (a : V → ℝ) (L : Finset (Finset V))
    (c : Finset V → ℝ) : Prop :=
  ∀ u v, u ≠ v → w u v = a u + a v - ∑ S ∈ L, if u ∈ S ∧ v ∈ S then c S else 0

/-- Occupancy penalty of one cluster. -/
def square [Fintype V] [Fintype B] (p : V → B) (S : Finset V) : ℝ :=
  ∑ i, (↑(#(S ∩ block p i)) : ℝ) ^ 2

/-- Sum of squared occupancies with the prescribed coefficients. -/
def energy [Fintype V] [Fintype B] (L : Finset (Finset V)) (c : Finset V → ℝ)
    (p : V → B) : ℝ := ∑ S ∈ L, c S * square p S

/-- Upper bounds on the reduction in ordered cost of a single swap. -/
def Bounds [Fintype V] (w : V → V → ℝ) (p : V → B) (g : B → B → ℝ) : Prop :=
  ∀ u v, cut w p - cut w (exchange p u v) ≤ g (p u) (p v)

/-- No sum in a quartet of distinct vertices strictly dominates both others. -/
def FourPoint (w : V → V → ℝ) : Prop :=
  ∀ u v s t, u ≠ v → u ≠ s → u ≠ t → v ≠ s → v ≠ t → s ≠ t →
    w u v + w s t ≤ max (w u s + w v t) (w u t + w v s)

variable [Fintype V] [Fintype B] {E : Type} [Fintype E]

/-- Finite metric on a set of vertices. -/
def MetricMatrix (w : V → V → ℝ) : Prop :=
  (∀ u v, w u v = w v u) ∧ (∀ u, w u u = 0) ∧ (∀ u v, u ≠ v → 0 < w u v) ∧
    (∀ u v t, w u v ≤ w u t + w v t)

/-- Strong triangle inequality restricted to distinct vertices. -/
def StrongTriangle (w : V → V → ℝ) : Prop :=
  ∀ u v t, u ≠ v → u ≠ t → v ≠ t → w u v ≤ max (w u t) (w v t)

/-- A common off-diagonal shift. -/
def lifted (w : V → V → ℝ) (D : ℝ) (u v : V) := if u = v then 0 else D + w u v

/-- The integer occupancy of a label in a set. -/
def countAt (p : V → B) (S : Finset V) (i : B) : ℤ :=
  ↑(#(S ∩ block p i))

/-- The number of vertices that change label. -/
def edits (p q : V → B) : ℕ := #(univ.filter fun x => p x ≠ q x)

/-- Ordinary vertices in the exceptional block have label `none`.
    All other blocks use labels of the form `some i`. -/
def Equitable (p : V → Option B) (S : Finset V) : Prop :=
  ∀ i j : B, countAt p S (some i) ≤ countAt p S (some j) + 1

/-- All colors have size n, with arbitrary blank count. -/
def Uniform (p : V → Option B) (n : ℕ) : Prop :=
  ∀ i : B, #(block p (some i)) = n

/-- Every ordinary block is full, and the special block has one reserved
    place for the exceptional vertex. -/
def Reserved (p : V → Option B) (n : ℕ) : Prop :=
  #(block p none) + 1 = n ∧ ∀ i : B, #(block p (some i)) = n

/-- The special block incurs a linear cost on its ordinary members. -/
def objective (L : Finset (Finset V)) (c : Finset V → ℝ)
    (fee : V → ℝ) (p : V → Option B) : ℝ :=
  (∑ v ∈ block p none, fee v) + energy L c p

/-- Trade a member of the special block for a vertex outside it. -/
def Trade (p q : V → Option B) (u v : V) : Prop :=
  block q none = insert v ((block p none).erase u)

/-- Ordered cut including a distinguished vertex in the special block.
    Its cost to each ordinary vertex v is z v in either direction. -/
def augmented (w : V → V → ℝ) (z : V → ℝ) (p : V → Option B) : ℝ :=
  cut w p + 2 * ∑ v, if p v = none then 0 else z v

abbrev Lane (n : ℕ) (B : Type) := (B × Fin n) ⊕ Fin (n-1)

/-- The exceptional vertex and its label are both represented by `none`. -/
def complete (p : V → Option B) : Option V → Option B
  | none => none
  | some v => p v

/-- Vertices that move when the final labels are renamed by a permutation. -/
def moved (p q : V → Option B) (σ : Equiv.Perm (Option B)) : Finset (Option V) :=
  univ.filter fun x => complete p x ≠ σ (complete q x)

/-- Original blocks from which at least one vertex moves. -/
def touched (p q : V → Option B) (σ : Equiv.Perm (Option B)) : Finset (Option B) :=
  (moved p q σ).image (complete p)

/-- The matrix of the distinguished vertex and the ordinary vertices. -/
def joined (w : V → V → ℝ) (z : V → ℝ) : Option V → Option V → ℝ
  | none, none => 0
  | none, some v => z v
  | some v, none => z v
  | some u, some v => w u v

/-- Number of old blocks with at least one departing vertex. -/
def changed (p q : V → B) : ℕ := #((univ.filter fun x => p x ≠ q x).image p)

/-- Pairwise optimality quantifies over all balanced repartitions
    changing at most two old blocks. -/
def Pairwise (w : V → V → ℝ) (p : V → B) (n : ℕ) : Prop :=
  ∀ q : V → B, Balanced q n → changed p q ≤ 2 → cut w p ≤ cut w q

/-- The assignments agree on the size of every block. -/
def Quotas (p q : V → B) : Prop := ∀ i, #(block p i) = #(block q i)

/-- Occupancy costs plus arbitrary assignment costs. -/
def loadCost (L : Finset (Finset V)) (c : Finset V → ℝ) (h : V → B → ℝ) (p : V → B) : ℝ :=
  (∑ v, h v (p v)) + energy L c p

/-- Total unit price of the clusters containing one vertex. -/
def pathPrice (L : Finset (Finset V)) (τ : Finset V → B → ℝ) (v : V) (i : B) : ℝ :=
  ∑ S ∈ L, if v ∈ S then τ S i else 0

/-- Prices lie between consecutive marginal costs. Each vertex
    minimizes its adjusted assignment cost. -/
def Certificate (L : Finset (Finset V)) (c : Finset V → ℝ) (h : V → B → ℝ)
    (p : V → B) (π : B → ℝ) (τ : Finset V → B → ℝ) : Prop :=
  (∀ S ∈ L, ∀ i, c S * (2 * (countAt p S i : ℝ) - 1) ≤ τ S i ∧
    τ S i ≤ c S * (2 * (countAt p S i : ℝ) + 1)) ∧
  ∀ v i, h v (p v) - π (p v) + pathPrice L τ v (p v) ≤ h v i - π i + pathPrice L τ v i

def bitsCost (L : Finset (Finset V)) (c : Finset V → ℕ) (h : V → B → ℕ) (p : V → B) : ℝ :=
  loadCost L (fun S => c S) (fun v i => h v i) p

def truncatedCost (L : Finset (Finset V)) (c : Finset V → ℕ) (h : V → B → ℕ) (p : V → B) : ℝ :=
  bitsCost L (fun S => c S / 2) (fun v i => h v i / 2) p

/-- The ordinary, crossing and exceptional entries of a symmetric matrix. -/
def combined (w : V → V → ℝ) (z : V → E → ℝ) (k : E → E → ℝ) :
    V ⊕ E → V ⊕ E → ℝ
  | .inl u, .inl v => w u v
  | .inl u, .inr e => z u e
  | .inr e, .inl u => z u e
  | .inr e, .inr d => k e d

/-- The unary coefficient for each ordinary assignment under a fixed
    placement of the exceptional vertices. -/
def residualFee (a : V → ℝ) (z : V → E → ℝ) (r : E → B) (n : ℕ) (v : V) (i : B) : ℝ :=
  -2 * ((n : ℝ) - #(block r i)) * a v - 2 * ∑ e ∈ block r i, z v e

/-- Representatives of the feasible placements up to renaming the labels. -/
def Covers (R : Finset (E → B)) (n : ℕ) : Prop :=
  ∀ e : E → B, (∀ i, #(block e i) ≤ n) → ∃ r ∈ R, ∃ σ : Equiv.Perm B, e = σ ∘ r

end BalancedExchange
-- END SHARED DEFINITIONS
