module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Broom

/-- A forest attached to a parent of weight p, with k children, m deeper
vertices and respective weight sums a (children) and s (deeper vertices). -/
inductive Forest (x : ℝ) : ℝ → ℕ → ℕ → ℝ → ℝ → Prop
  | nil {p} (hp : 0 ≤ p) : Forest x p 0 0 0 0
  | cons {p y a b s t : ℝ} {i j k m : ℕ}
      (hp : 0 ≤ p) (hy : 0 ≤ y) (edge : p + b ≤ x * y)
      (branch : Forest x y i j b t) (rest : Forest x p k m a s) :
      Forest x p (k+1) (i+j+m) (y+a) (b+t+s)

def SubAdd (f : ℕ → ℝ) := ∀ i j, f (i+j) ≤ f i + f j

structure Profile (x : ℝ) (r h : ℕ → ℝ) : Prop where
  rz : r 0 = 0
  hz : h 0 = 0
  rp : ∀ i, 0 ≤ r i
  hp : ∀ i, 0 ≤ h i
  rs : SubAdd r
  hs : SubAdd h
  step : ∀ i, r (i+1) * (x - r i) = 1
  mass : ∀ i, h (i+1) = r (i+1) * (1 + h i)

def gain (r : ℕ → ℝ) (i : ℕ) := r (i+1) - r 1

def tail (r h : ℕ → ℝ) (i : ℕ) := r (i+1) * h i

/-- Weight of the first vertex of the path with unit parent. -/
def pathRatio (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => 1 / (x - pathRatio x j)

/-- Sum of the weights on the path with unit parent. -/
def pathMass (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => pathRatio x (j+1) * (1 + pathMass x j)

/-- The path polynomial with initial values one and x. -/
def pathPolynomial (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | j+2 => x * pathPolynomial x (j+1) - pathPolynomial x j

/-- Weight beyond the first vertex of a path. -/
def pathDeep (x : ℝ) (j : ℕ) := pathMass x j - pathRatio x j

/-- The cost F of a path attached to the root. -/
def pathCost (j : ℕ) (x : ℝ) := 1 + x + pathDeep x j

/-- Data at a root of degree d and weight one. The first layer has mass x,
and S denotes the total mass including the root. -/
structure RootData (n d : ℕ) (x S : ℝ) : Prop where
  degree : 2 ≤ d
  size : d < n
  pos : 0 < x
  square : (d : ℝ) ≤ x^2
  forest : Forest (max 2 x) 1 d (n-d-1) x (S-1-x)

/-- A positive adjacency eigenvector with maximum weight one at o. -/
structure Peak {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : V) (x : ℝ) (w : V → ℝ) : Prop where
  pos : ∀ v, 0 < w v
  bound : ∀ v, w v ≤ 1
  root : w o = 1
  equation : ∀ v, (∑ u ∈ G.neighborFinset v, w u) = x * w v

/-- The nonempty handle of a broom, indexed by its parent, first vertex, and
vertex set. The neighbor sets rule out chords and extra branches. -/
inductive Handle {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : V → V → Finset V → Prop
  | tip {p u : V} (hne : p ≠ u) (leaf : G.neighborFinset u = {p}) :
      Handle G p u {u}
  | step {p u v : V} {T : Finset V} (hp : p ∉ insert u T) (hu : u ∉ T)
      (edge : G.neighborFinset u = {p, v}) (rest : Handle G u v T) :
      Handle G p u (insert u T)

/-- A handle of length m and five leaves at o exhaust the graph. -/
def RootBroom {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (o : V) (m : ℕ) : Prop :=
  ∃ (u : V) (A L : Finset V),
    Handle G o u A ∧ #A = m ∧ #L = 5 ∧ Disjoint A L ∧
    A ∪ L = univ.erase o ∧ G.neighborFinset o = insert u L ∧
    ∀ v ∈ L, G.neighborFinset v = {o}

/-- The broom has leaves on the left, and the right summand lists the root
followed by its handle in order. -/
def broomGraph (m : ℕ) : SimpleGraph (Fin 5 ⊕ Fin (m+1)) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | .inl _, .inr j => j.val = 0
    | .inr i, .inr j => i.val + 1 = j.val
    | _, _ => False

/-- A positive adjacency eigenvector normalized to total mass one. -/
structure UnitMass {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : ℝ) (w : V → ℝ) : Prop where
  pos : ∀ v, 0 < w v
  total : ∑ v, w v = 1
  equation : ∀ v, (∑ u ∈ G.neighborFinset v, w u) = x * w v

/-- The path p is prescribed from its root at index zero through index i.
Every internal vertex has just its predecessor and successor as neighbors. -/
structure BroomPrefix {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (L : Finset V) (p : ℕ → V) (i : ℕ) : Prop where
  len : 2 ≤ i
  leaves : #L = 5
  root : p 0 = o
  neighbors : G.neighborFinset o = insert (p 1) L
  leaf : ∀ v ∈ L, G.neighborFinset v = {o}
  inj : Set.InjOn p (Set.Iic i)
  off : ∀ j, j ≤ i → p j ∉ L
  path : ∀ j, j+2 ≤ i → G.neighborFinset (p (j+1)) = {p j, p (j+2)}

/-- The endpoint p i has distinct neighbors outside the prescribed prefix. -/
structure FirstFork {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (L : Finset V) (p : ℕ → V) (i : ℕ) : Prop
    extends BroomPrefix G o L p i where
  fork : ∃ a b : V, a ≠ b ∧ a ∉ L ∧ b ∉ L ∧
    (∀ j, j ≤ i → a ≠ p j ∧ b ≠ p j) ∧ G.Adj (p i) a ∧ G.Adj (p i) b

/-- A path of length i with five leaves attached to the initial vertex
and two leaves attached to the final vertex. The size excludes extra vertices. -/
def RootFork {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (i : ℕ) : Prop :=
  Fintype.card V = i + 8 ∧ ∃ (L : Finset V) (p : ℕ → V) (a b : V),
    BroomPrefix G o L p i ∧ a ≠ b ∧ a ∉ L ∧ b ∉ L ∧
    (∀ j, j ≤ i → a ≠ p j ∧ b ≠ p j) ∧
    G.neighborFinset a = {p i} ∧ G.neighborFinset b = {p i} ∧
    G.neighborFinset (p i) = {p (i-1), a, b}

/-- An explicit forked broom. The left summand consists of the leaves. -/
def forkGraph (i : ℕ) : SimpleGraph (Fin 7 ⊕ Fin (i+1)) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | .inl k, .inr j => j.val = if k.val < 5 then 0 else i
    | .inr a, .inr b => a.val + 1 = b.val
    | _, _ => False

end Broom
-- END SHARED DEFINITIONS
