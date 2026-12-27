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

/-!
# Beyond pairwise optimality in balanced graph partitioning

The cut sums ordered pairs. A label map is balanced when every block
has size n. For symmetric four-point costs the pairwise bounds on
single swaps control the gap to every other balanced assignment.
The coefficient is attained with zero-one off-diagonal costs.

With one arbitrary vertex, ordinary vertices may share its label,
represented by none. Starting with equitable full colors, every
prescribed trade has an equitable realization within n + 1 edits.
The lower bound permits every relabeling.
For a set of exceptional vertices, prices certify optimality separately
for each feasible grouping. With at most d exceptions, each balanced
target can be matched or bettered within d * n^2 edits starting from
swap stability on the exception-free blocks. For d ≥ 2 metric examples
show the order is sharp up to saturation. Costs are real numbers.
-/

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

/-- A pairwise optimum with a better balanced target. Every strict
    improvement has a prescribed gain and quantitative lower bounds
    both on the edit distance and on the number of old labels touched. -/
def Distant {X B : Type} [DecidableEq B] [Fintype X] [Fintype B]
    (w : X → X → ℝ) (x : X → B) (n d : ℕ) : Prop :=
  Balanced x n ∧ Pairwise w x n ∧
    (∃ y : X → B, Balanced y n ∧ cut w y < cut w x) ∧
    ∀ y : X → B, Balanced y n → cut w y < cut w x →
      cut w x - cut w y = 1 ∧
      min (Fintype.card B * n) (d*n^2) ≤ 48 * edits x y ∧
      min (Fintype.card B) (d*n^2) ≤ 48 * changed x y

/-- A metric example with at most d exceptions leaving an ultrametric. -/
def FarExample (k n d : ℕ) : Prop :=
  ∃ (V E B : Type) (_ : Fintype V) (_ : Fintype E) (_ : Fintype B)
    (_ : DecidableEq B) (w : V ⊕ E → V ⊕ E → ℝ) (x : V ⊕ E → B),
    Fintype.card B = k ∧ Fintype.card E ≤ d ∧ MetricMatrix w ∧
    FourPoint (fun u v : V => w (.inl u) (.inl v)) ∧
    StrongTriangle (fun u v : V => w (.inl u) (.inl v)) ∧ Distant w x n d

end BalancedExchange
-- END SHARED DEFINITIONS

open BalancedExchange

namespace BalancedExchangeChallenge

variable {V B : Type} [DecidableEq V] [DecidableEq B] {n : ℕ}
  {w : V → V → ℝ} {a : V → ℝ} {L : Finset (Finset V)} {c : Finset V → ℝ}
  {p q : V → B} {i j : B} {d : ℝ} {g : B → B → ℝ}

theorem four_of_rep (sym : ∀ u v, w u v = w v u) (rep : Represents w a L c)
    (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 ≤ c S) : FourPoint w := by sorry

theorem flat_triangle (sym : ∀ u v, w u v = w v u) (rep : Represents w (fun _ => d) L c)
    (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 ≤ c S) : StrongTriangle w := by sorry

theorem lifted_four (four : FourPoint w) (d : ℝ) : FourPoint (lifted w d) := by sorry

theorem lifted_strong (strong : StrongTriangle w) (d : ℝ) : StrongTriangle (lifted w d) := by sorry

variable [Fintype V]

theorem metric_lift (sym : ∀ u v, w u v = w v u) : ∃ d, MetricMatrix (lifted w d) := by sorry

theorem representation (sym : ∀ u v, w u v = w v u) (four : FourPoint w) :
    ∃ (a : V → ℝ) (L : Finset (Finset V)) (c : Finset V → ℝ),
      Hierarchy L ∧ (∀ S ∈ L, 0 ≤ c S) ∧ Represents w a L c := by sorry

variable [Fintype B]

theorem lift_invariant (w : V → V → ℝ) (hp : Balanced p n) (hq : Balanced q n) (d : ℝ) :
    cut (lifted w d) p - cut (lifted w d) q = cut w p - cut w q := by sorry

theorem sharp_gap (ne : i ≠ j) (n : ℕ) :
    ∃ (w : (B × Fin n) → (B × Fin n) → ℝ) (p q : (B × Fin n) → B) (g : B → B → ℝ),
      (∀ u v, w u v = w v u) ∧ (∀ u, w u u = 0) ∧ (∀ u v, w u v = 0 ∨ w u v = 1) ∧
      StrongTriangle w ∧ FourPoint w ∧ Balanced p n ∧ Balanced q n ∧ (∀ a b, 0 ≤ g a b) ∧ Bounds w p g ∧
      (∀ u v, g u v = if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then 2 else 0) ∧
      (∑ a, ∑ b, g a b) = 4 ∧ cut w p - cut w q = 2 * (↑(n / 2 : ℕ) : ℝ) ∧
      (∀ r : B × Fin n → B, Balanced r n → cut w q ≤ cut w r) := by sorry

variable [Nonempty B]

theorem gap (h : Represents w a L c) (lam : Hierarchy L)
    (pos : ∀ S ∈ L, 0 ≤ c S) (hp : Balanced p n) (hq : Balanced q n)
    (nn : ∀ i j, 0 ≤ g i j) (bound : Bounds w p g) :
    2 * (cut w p - cut w q) ≤ (↑(n / 2 : ℕ) : ℝ) * ∑ i, ∑ j, g i j := by sorry

theorem stable (h : Represents w a L c) (lam : Hierarchy L)
    (pos : ∀ S ∈ L, 0 ≤ c S) (hp : Balanced p n)
    (local_min : ∀ u v, cut w p ≤ cut w (exchange p u v))
    (q : V → B) (hq : Balanced q n) :
    cut w p ≤ cut w q := by sorry

theorem quartet_bound (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hp : Balanced p n) (hq : Balanced q n)
    (nn : ∀ i j, 0 ≤ g i j) (bound : Bounds w p g) :
    2 * (cut w p - cut w q) ≤ (↑(n / 2 : ℕ) : ℝ) * ∑ i, ∑ j, g i j := by sorry

end BalancedExchangeChallenge

namespace BalancedExchangeChallenge

variable {V B : Type} [DecidableEq V] [DecidableEq B] [Fintype V]
  {w : V → V → ℝ} {z : V → ℝ} {a : V → ℝ} {L : Finset (Finset V)} {c : Finset V → ℝ}
  {p q : V → Option B} {n : ℕ} {u v : V} {g : ℝ} {fee : V → ℝ} {x y : Option V → Option B}

omit [DecidableEq V] in
theorem joined_cut (w : V → V → ℝ) (z : V → ℝ) (p : V → Option B) :
    cut (joined w z) (complete p) = augmented w z p := by sorry

omit [DecidableEq V] in
theorem complete_spec (p : V → Option B) (n : ℕ) :
    Balanced (complete p) n ↔ Reserved p n := by sorry

variable [Fintype B]

theorem distinguished_difference (rep : Represents w a L c)
    (hp : Reserved p n) (hq : Reserved q n) (z : V → ℝ) :
    augmented w z p - augmented w z q =
      objective L c (fun v => 2 * (a v - z v)) p - objective L c (fun v => 2 * (a v - z v)) q := by sorry

theorem equity (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 < c S) (hp : Reserved p n)
    (bound : ∀ u v, p u ≠ none → p v ≠ none →
      objective L c fee p ≤ objective L c fee (exchange p u v)) :
    ∀ S ∈ L, Equitable p S := by sorry

variable [Nonempty B]

theorem realize_uniform (lam : Hierarchy L) (hp : Uniform p n)
    (even : ∀ S ∈ L, Equitable p S) (hu : p u = none) (hv : p v ≠ none) :
    ∃ r, Uniform r n ∧ Trade p r u v ∧ (∀ S ∈ L, Equitable r S) ∧ edits p r ≤ n + 1 := by sorry

theorem realize (lam : Hierarchy L) (hp : Reserved p n)
    (even : ∀ S ∈ L, Equitable p S) (hu : p u = none) (hv : p v ≠ none) :
    ∃ r, Reserved r n ∧ Trade p r u v ∧ (∀ S ∈ L, Equitable r S) ∧ edits p r ≤ n + 1 := by sorry

theorem trade_gap (lam : Hierarchy L) (pos : ∀ S ∈ L, 0 ≤ c S)
    (hp : Reserved p n) (hq : Reserved q n) (old : ∀ S ∈ L, Equitable p S)
    (bound : ∀ u v r, p u = none → p v ≠ none → Reserved r n → Trade p r u v →
      (∀ S ∈ L, Equitable r S) → edits p r ≤ n + 1 →
      objective L c fee p - objective L c fee r ≤ g) :
    objective L c fee p - objective L c fee q ≤
      (↑(#(block p none \ block q none)) : ℝ) * g := by sorry

theorem augmented_gap (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hp : Reserved p n) (hq : Reserved q n)
    (stable : ∀ u v, p u ≠ none → p v ≠ none →
      augmented w z p ≤ augmented w z (exchange p u v))
    (bound : ∀ u v r, p u = none → p v ≠ none → Reserved r n → Trade p r u v →
      edits p r ≤ n + 1 → augmented w z p - augmented w z r ≤ g) :
    augmented w z p - augmented w z q ≤
      (↑(#(block p none \ block q none)) : ℝ) * g := by sorry

theorem radius (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hp : Reserved p n) (hq : Reserved q n)
    (stable : ∀ u v, p u ≠ none → p v ≠ none →
      augmented w z p ≤ augmented w z (exchange p u v))
    (better : augmented w z q < augmented w z p) :
    ∃ u v r, p u = none ∧ p v ≠ none ∧ Reserved r n ∧ Trade p r u v ∧
      edits p r ≤ n + 1 ∧ augmented w z r < augmented w z p := by sorry

theorem pair_radius (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hx : Balanced x n) (pair : Pairwise (joined w z) x n)
    (hy : Balanced y n) (better : cut (joined w z) y < cut (joined w z) x) :
    ∃ r : Option V → Option B, Balanced r n ∧ cut (joined w z) r < cut (joined w z) x ∧
      edits x r ≤ n+1 ∧ 3 ≤ changed x r ∧ changed x r ≤ min (Fintype.card B + 1) (n+1) := by sorry

theorem sharp_radius {m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    ∃ (w : Lane n (Fin m) → Lane n (Fin m) → ℝ) (z : Lane n (Fin m) → ℝ)
      (x y : Option (Lane n (Fin m)) → Option (Fin m)),
      (∀ u v, w u v = w v u) ∧ (∀ u, w u u = 0) ∧ (∀ u v, 0 ≤ w u v) ∧
      (∀ u, 0 ≤ z u) ∧ StrongTriangle w ∧ FourPoint w ∧ Balanced x n ∧ Pairwise (joined w z) x n ∧
      Balanced y n ∧ cut (joined w z) y < cut (joined w z) x ∧
      edits x y = n+1 ∧ changed x y = min (m+1) (n+1) ∧
      ∀ r : Option (Lane n (Fin m)) → Option (Fin m), Balanced r n →
        cut (joined w z) r < cut (joined w z) x →
        cut (joined w z) x - cut (joined w z) r = 1 ∧
        n+1 ≤ edits x r ∧ min (m+1) (n+1) ≤ changed x r := by sorry

end BalancedExchangeChallenge

namespace BalancedExchangeChallenge

variable {V B E : Type} [DecidableEq V] [DecidableEq B] [Fintype V] [Fintype B] [Fintype E]
  {p q : V → B} {L : Finset (Finset V)} {c : Finset V → ℝ} {h : V → B → ℝ}
  {π : B → ℝ} {τ : Finset V → B → ℝ}
  {r : E → B} {n : ℕ} {w : V → V → ℝ} {a : V → ℝ}
  {x : V ⊕ E → B} {R : Finset (E → B)}

theorem certificate_sound (nn : ∀ S ∈ L, 0 ≤ c S) (cert : Certificate L c h p π τ)
    (same : Quotas p q) : loadCost L c h p ≤ loadCost L c h q := by sorry

theorem alternative (lam : Hierarchy L) (nn : ∀ S ∈ L, 0 ≤ c S) (h : V → B → ℝ) (p : V → B) :
    (∃ π τ, Certificate L c h p π τ) ∨
    ∃ q, Quotas p q ∧ (∀ S ∈ L, ∀ i, |countAt q S i - countAt p S i| ≤ 1) ∧
      loadCost L c h q < loadCost L c h p := by sorry

theorem certificate_iff (lam : Hierarchy L) (nn : ∀ S ∈ L, 0 ≤ c S) :
    (∃ π τ, Certificate L c h p π τ) ↔ ∀ q, Quotas p q → loadCost L c h p ≤ loadCost L c h q := by sorry

theorem phase (L : Finset (Finset V)) (b : Finset V → ℕ) (d : V → B → ℕ)
    (m : ℕ) (path : ℕ → V → B)
    (best : ∀ q, Quotas (path 0) q → truncatedCost L b d (path 0) ≤ truncatedCost L b d q)
    (decrease : ∀ t < m, Quotas (path t) (path (t+1)) ∧
      bitsCost L b d (path (t+1)) < bitsCost L b d (path t)) :
    m ≤ Fintype.card V + #L * (Fintype.card V)^2 := by sorry

theorem residual_difference (rep : Represents w a L c) (hp : Balanced (Sum.elim p r) n)
    (hq : Balanced (Sum.elim q r) n) (z : V → E → ℝ) (k : E → E → ℝ) :
    cut (combined w z k) (Sum.elim p r) - cut (combined w z k) (Sum.elim q r) =
      loadCost L c (residualFee a z r n) p - loadCost L c (residualFee a z r n) q := by sorry

theorem grouped_price (rep : Represents w a L c) (lam : Hierarchy L)
    (nn : ∀ S ∈ L, 0 ≤ c S) (hp : Balanced (Sum.elim p r) n) (z : V → E → ℝ) (k : E → E → ℝ) :
    (∃ π τ, Certificate L c (residualFee a z r n) p π τ) ↔
      ∀ q, Balanced (Sum.elim q r) n →
        cut (combined w z k) (Sum.elim p r) ≤ cut (combined w z k) (Sum.elim q r) := by sorry

theorem global_certificate (rep : Represents w a L c) (lam : Hierarchy L)
    (nn : ∀ S ∈ L, 0 ≤ c S) (hx : Balanced x n) (cover : Covers R n)
    (z : V → E → ℝ) (k : E → E → ℝ) :
    (∀ y : V ⊕ E → B, Balanced y n → cut (combined w z k) x ≤ cut (combined w z k) y) ↔
      ∀ r ∈ R, (∀ i, #(block r i) ≤ n) → ∃ p π τ, Balanced (Sum.elim p r) n ∧
        Certificate L c (residualFee a z r n) p π τ ∧
        cut (combined w z k) x ≤ cut (combined w z k) (Sum.elim p r) := by sorry

variable [DecidableEq E] {y : V ⊕ E → B} {z : V → E → ℝ} {k : E → E → ℝ}

theorem proximity (sym : ∀ u v, w u v = w v u) (four : FourPoint w)
    (hx : Balanced x n) (hy : Balanced y n)
    (stable : ∀ u v, (∀ e, x (.inl u) ≠ x (.inr e)) → (∀ e, x (.inl v) ≠ x (.inr e)) →
      cut (combined w z k) x ≤ cut (combined w z k) (exchange x (.inl u) (.inl v))) :
    ∃ t, Balanced t n ∧ cut (combined w z k) t ≤ cut (combined w z k) y ∧
      edits x t ≤ Fintype.card E * n^2 := by sorry

end BalancedExchangeChallenge

namespace BalancedExchangeChallenge

variable {k n d : ℕ}

theorem sharp_order (hk : 3 ≤ k) (hn : 2 ≤ n) (hd : 2 ≤ d) : FarExample k n d := by sorry

end BalancedExchangeChallenge
