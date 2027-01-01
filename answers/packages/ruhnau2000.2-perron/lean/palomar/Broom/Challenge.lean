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

/-!
# The largest share of eigenvector centrality

The optimization ranges over finite connected simple undirected graphs.
A positive weight vector satisfies the adjacency eigenvector equations when the weights of the neighbors of
each vertex sum to its own weight times a common number x. The Perron results prove
existence, uniqueness up to scale and dominance over all eigenvalue norms.

`UnitMass` sets the total weight equal to one. `starShare` and `broomShare` bound the
weight of any designated vertex o in that normalization. Equality characterizes the
star centered at o through order eight, starting at order three, and the broom
rooted at o from order nine. `RootBroom` gives the exact neighbor sets along its
handle, with five extra leaves at the root. `broomGraph` uses the right summand for
the root and the ordered path. The attainment statements construct eigenvectors on
the extremal graphs.

`Peak` sets the largest entry equal to one at o. `graphStar` and `graphBroom` give
the sharp lower bound on total weight in that normalization. `normalizePeak`
relates the normalizations. `starDeficit` and `broomDeficit` maximize the sum of
deficits from one. `tinyOrders` covers the singleton and the edge.

`peakRadius`, `peakForest` and `graphRootData` pass from graphs to scalar constraints.
A forest is attached to a parent of known weight. Its child count k and its deeper
count m correspond to separate mass sums. The path formulas at and above two,
decreasing increments, and strict subadditivity control the first layer and total
mass. The path polynomial identity gives the stronger bound on deeper mass at
and above the square root of five.

For degree six, the secular equation determines a unique parameter between
2.48 and 2.5. The derivative bound makes the cost strictly increasing from that
root. The endpoint comparison and convergence give limiting share one quarter.
The remaining comparisons treat small spectral radii and the other degrees.
The uniform comparison applies from path length three. The scalar optimizations
identify the necessary degree and parameter for each equality case.

`radiusStability` puts the spectral parameter close to 5/2 at large order
and mass at most a little above four. In a `BroomPrefix`, p lists the handle
starting with the root, and L consists of the leaves attached to the root.
At a `FirstFork`, the terminal vertex has at least two further neighbors.
`firstForkGap` bounds the excess over four in terms of the weight there.
`forkStability` puts this fork arbitrarily far from the root unless the graph
is a broom. In `peakStability`, the sum of the absolute errors on the leaves
and along the path through depth R, the mass outside these vertices, and
the geometric tail beyond R is less than the prescribed tolerance.
`eventualBroom` characterizes mass at most four at sufficiently large order.
`RootFork` describes the second extremizer from order 64. Its total weight
lies strictly above four and below four plus 128 divided by two to the power
of the order. `secondExtremum` characterizes that interval, `forkAttainment`
realizes the shape and `forkLimit` gives the sharp asymptotic constant.
-/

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

open Broom
open scoped Classical

namespace BroomChallenge

theorem tree (x : ℝ) (r h : ℕ → ℝ) (H : Profile x r h)
    (p a s : ℝ) (k m : ℕ) (F : Forest x p k m a s) :
    r (k+m) * p ≤ a ∧ h (k+m) * p ≤ a+s := by sorry

theorem merge (f : ℕ → ℝ) (hz : f 0 = 0)
    (hd : Antitone (fun i => f (i+1) - f i)) : SubAdd f := by sorry

theorem costs (x : ℝ) (r h c : ℕ → ℝ) (H : Profile x r h)
    (hr : Antitone (fun i => gain r (i+1) - gain r i))
    (hc : SubAdd c) (hz : c 0 = 0) (he : ∀ i, c i ≤ tail r h i)
    (p a s : ℝ) (k m : ℕ) (F : Forest x p k m a s) :
    (k * r 1 + gain r m) * p ≤ a ∧ c m * p ≤ s := by sorry

theorem slope (q z l v : ℝ) (hq : 0 < q) (hu : q ≤ 51/100)
    (hz : 0 < z) (hb : z ≤ q^2) (hl : 3 ≤ l)
    (hroot : 2*q-1 ≤ z^2*q^2)
    (hv : l*z*q^2 - (2*q-1)/(1-q)^2 ≤ (1-q^2)*v) : 0 < v := by sorry

theorem limitCost (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    1 + (q + 1/q) + q^2/(1-q) = 4 + (2*q-1)^2/(q*(1-q)) := by sorry

theorem pathClosed (q : ℝ) (hq : 0 < q) (hu : q < 1) (j : ℕ) :
    pathRatio (q + 1/q) j = q*(1-q^(2*j))/(1-q^(2*j+2)) ∧
    pathMass (q + 1/q) j = q*(1-q^j)/((1-q)*(1+q^(j+1))) := by sorry

theorem pathBoundary (j : ℕ) :
    pathRatio 2 j = (j : ℝ)/(j+1) ∧ pathMass 2 j = (j : ℝ)/2 := by sorry

theorem pathIncrements (x : ℝ) (hx : 2 ≤ x) :
    StrictMono (pathRatio x) ∧ StrictMono (pathMass x) ∧
    StrictAnti (fun i => pathRatio x (i+1) - pathRatio x i) ∧
    Antitone (fun i => pathMass x (i+1) - pathMass x i) := by sorry

theorem strictMerge (f : ℕ → ℝ) (hz : f 0 = 0)
    (hd : StrictAnti (fun i => f (i+1) - f i))
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : f (i+j) < f i + f j := by sorry

theorem pathProfile (x : ℝ) (hx : 2 ≤ x) :
    Profile x (pathRatio x) (pathMass x) ∧
    StrictAnti (fun i => gain (pathRatio x) (i+1) - gain (pathRatio x) i) := by sorry

theorem pathDeterminant (x : ℝ) (k j : ℕ) (hkj : k ≤ j) :
    pathPolynomial x (k+1) * pathPolynomial x (j+1) -
      pathPolynomial x k * pathPolynomial x (j+2) = pathPolynomial x (j-k) := by sorry

theorem deepIncrement (x : ℝ) (hx : 2 ≤ x) (j : ℕ) :
    pathDeep x (j+2) - pathDeep x (j+1) =
      (∑ k ∈ range (j+1), pathPolynomial x (k+1)) /
        (pathPolynomial x (j+1) * pathPolynomial x (j+2)) := by sorry

theorem tailSubadditive (x : ℝ) (hx : Real.sqrt 5 ≤ x) :
    Antitone (fun i => pathDeep x (i+2) - pathDeep x (i+1)) ∧
    SubAdd (fun i => pathDeep x (i+1)) := by sorry

theorem pathTree (x : ℝ) (hx : 2 ≤ x) (p a s : ℝ) (k m : ℕ)
    (F : Forest x p k m a s) :
    pathRatio x (k+m) * p ≤ a ∧ pathMass x (k+m) * p ≤ a+s := by sorry

theorem rootCosts (x : ℝ) (hx : 2 ≤ x) (a s : ℝ) (k m : ℕ)
    (F : Forest x 1 (k+1) m a s) :
    (k : ℝ)/x + pathRatio x (m+1) ≤ a ∧ pathRatio x 2 * pathMass x m ≤ s := by sorry

theorem strongRootCosts (x : ℝ) (hx : Real.sqrt 5 ≤ x) (a s : ℝ) (k m : ℕ)
    (F : Forest x 1 (k+1) m a s) : pathDeep x (m+1) ≤ s := by sorry

theorem pathAntitone (j : ℕ) :
    AntitoneOn (fun x => pathRatio x j) (Set.Ici 2) ∧
    AntitoneOn (fun x => pathMass x j) (Set.Ici 2) ∧
    AntitoneOn (fun x => pathDeep x j) (Set.Ici 2) := by sorry

theorem pathLimit (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    Filter.Tendsto (pathRatio (q+1/q)) Filter.atTop (nhds q) ∧
    Filter.Tendsto (pathDeep (q+1/q)) Filter.atTop (nhds (q^2/(1-q))) := by sorry

theorem degreeSixRoot (j : ℕ) (hj : 2 ≤ j) :
    ∃ μ : ℝ, 62/25 < μ ∧ μ < 5/2 ∧ μ = 5/μ + pathRatio μ j ∧
      ∀ x : ℝ, 2 ≤ x → x = 5/x + pathRatio x j → x = μ := by sorry

theorem pathDerivative (q : ℝ) (hq : 0 < q) (hu : q < 1) (j : ℕ) (hj : 1 ≤ j) :
    (j+1 : ℝ)*q^(j+2) - (2*q-1)/(1-q)^2 ≤
      (1-q^2) * deriv (pathCost j) (q+1/q) := by sorry

theorem feasibleIncreasing (j : ℕ) (hj : 2 ≤ j) (μ : ℝ) (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ j) :
    StrictMonoOn (pathCost j) (Set.Ici μ) := by sorry

theorem degreeSixBound (j : ℕ) (hj : 2 ≤ j) (μ : ℝ) (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ j) (x s : ℝ) (hx : 2 ≤ x)
    (F : Forest x 1 6 (j-1) x s) :
    pathCost j μ ≤ 1+x+s ∧ (pathCost j μ = 1+x+s → x = μ) := by sorry

theorem degreeSixUpper (j : ℕ) (hj : 2 ≤ j) (μ : ℝ) (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ j) :
    pathCost j μ < pathCost j (5/2) ∧ pathCost j (5/2) < 4 := by sorry

theorem degreeSixLimit (μ : ℕ → ℝ)
    (hμ : ∀ j : ℕ, 2 ≤ j → 2 ≤ μ j ∧ μ j = 5/μ j + pathRatio (μ j) j) :
    Filter.Tendsto μ Filter.atTop (nhds (5/2)) ∧
    Filter.Tendsto (fun j => 1 / pathCost j (μ j)) Filter.atTop (nhds (1/4)) := by sorry

theorem upperAtNine (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ 3) :
    pathCost 3 μ < 1 + Real.sqrt 8 := by sorry

theorem smallRadius (n d : ℕ) (x S : ℝ) (R : RootData n d x S)
    (h : d+1 < n) (hx : x ≤ Real.sqrt 5) :
    (n ≤ 9 → 1 + Real.sqrt ((n:ℝ)-1) < S) ∧ (10 ≤ n → 4 < S) := by sorry

theorem degreeSevenEight (n d : ℕ) (x S : ℝ) (R : RootData n d x S)
    (h : d+1 < n) (hd : d = 7 ∨ d = 8) : pathCost (n-6) (5/2) < S := by sorry

theorem uniformComparison (m : ℕ) (hm : 3 ≤ m) (x : ℝ) (hx : Real.sqrt 5 ≤ x) :
    pathCost m (5/2) < pathCost (m+1) x := by sorry

theorem lowDegree (n d : ℕ) (x S : ℝ) (R : RootData n d x S)
    (h : d+1 < n) (hd : d ≤ 5) (hx : Real.sqrt 5 ≤ x) :
    (n ≤ 8 → 1 + Real.sqrt ((n:ℝ)-1) < S) ∧
    (9 ≤ n → pathCost (n-6) (5/2) < S) := by sorry

theorem starOptimum (n d : ℕ) (x S : ℝ) (R : RootData n d x S) (hn : n ≤ 8) :
    1 + Real.sqrt ((n:ℝ)-1) ≤ S ∧
    (1 + Real.sqrt ((n:ℝ)-1) = S → d+1 = n ∧ x = Real.sqrt ((n:ℝ)-1)) := by sorry

theorem broomOptimum (n d : ℕ) (x S : ℝ) (R : RootData n d x S) (hn : 9 ≤ n)
    (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ (n-6)) :
    pathCost (n-6) μ ≤ S ∧ (pathCost (n-6) μ = S → d = 6 ∧ x = μ) := by sorry

theorem peakForest {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (y : ℝ) (hy : x ≤ y) :
    Forest y 1 (G.degree o) (Fintype.card V - G.degree o - 1)
      x ((∑ v, w v) - 1 - x) := by sorry

theorem peakRadius {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 3 ≤ Fintype.card V) :
    1 < x ∧ x ≤ G.degree o ∧ 2 ≤ G.degree o ∧ (G.degree o : ℝ) ≤ x^2 ∧
    ((G.degree o : ℝ) = x^2 ↔ G = SimpleGraph.starGraph o) := by sorry

theorem graphRootData {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 3 ≤ Fintype.card V) :
    RootData (Fintype.card V) (G.degree o) x (∑ v, w v) := by sorry

theorem tinyOrders {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : Fintype.card V ≤ 2) :
    G = SimpleGraph.starGraph o ∧ (∀ v, w v = 1) ∧ x + 1 = Fintype.card V := by sorry

theorem graphStar {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 3 ≤ Fintype.card V) (hu : Fintype.card V ≤ 8) :
    1 + Real.sqrt ((Fintype.card V:ℝ)-1) ≤ ∑ v, w v ∧
    (1 + Real.sqrt ((Fintype.card V:ℝ)-1) = ∑ v, w v ↔ G = SimpleGraph.starGraph o) := by sorry

theorem graphBroom {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 9 ≤ Fintype.card V)
    (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ (Fintype.card V - 6)) :
    pathCost (Fintype.card V - 6) μ ≤ ∑ v, w v ∧
    (pathCost (Fintype.card V - 6) μ = ∑ v, w v ↔ RootBroom G o (Fintype.card V - 6)) := by sorry

theorem starAttainment {V : Type} [Fintype V] [DecidableEq V] (o : V)
    (hn : 3 ≤ Fintype.card V) (hu : Fintype.card V ≤ 8) :
    (SimpleGraph.starGraph o).Connected ∧
    ∃ w : V → ℝ, Peak (SimpleGraph.starGraph o) o (Real.sqrt ((Fintype.card V:ℝ)-1)) w ∧
      1 + Real.sqrt ((Fintype.card V:ℝ)-1) = ∑ v, w v := by sorry

theorem broomAttainment (m : ℕ) (h : 3 ≤ m) (μ : ℝ) (hm : 2 ≤ μ)
    (he : μ = 5/μ + pathRatio μ m) :
    Fintype.card (Fin 5 ⊕ Fin (m+1)) = m+6 ∧ (broomGraph m).Connected ∧
    RootBroom (broomGraph m) (.inr 0) m ∧
    ∃ w : Fin 5 ⊕ Fin (m+1) → ℝ, Peak (broomGraph m) (.inr 0) μ w ∧
      pathCost m μ = ∑ v, w v := by sorry

theorem perronExists {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) :
    ∃ (x : ℝ) (w : V → ℝ), UnitMass G x w := by sorry

theorem perronDominates {V K : Type} [Fintype V] [NormedField K] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : ℝ) (w : V → ℝ) (E : UnitMass G x w)
    (y : K) (z : V → K) (ne : ∃ v, z v ≠ 0)
    (eqn : ∀ v, (∑ u ∈ G.neighborFinset v, z u) = y * z v) :
    ‖y‖ ≤ x := by sorry

theorem perronUnique {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.Connected) (x y : ℝ) (w z : V → ℝ) (hw : ∀ v, 0 < w v) (hz : ∀ v, 0 < z v)
    (ew : ∀ v, (∑ u ∈ G.neighborFinset v, w u) = x * w v)
    (ez : ∀ v, (∑ u ∈ G.neighborFinset v, z u) = y * z v) :
    x = y ∧ ∃ c : ℝ, 0 < c ∧ ∀ v, w v = c * z v := by sorry

theorem normalizePeak {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w) :
    UnitMass G x (fun v => w v / ∑ u, w u) ∧
    (∀ v, w v / (∑ u, w u) ≤ 1 / (∑ u, w u)) ∧
    (∑ v, (1-w v)) = (Fintype.card V:ℝ) - ∑ v, w v := by sorry

theorem starShare {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (x : ℝ) (w : V → ℝ)
    (E : UnitMass G x w) (hn : 3 ≤ Fintype.card V) (hu : Fintype.card V ≤ 8) (o : V) :
    w o ≤ 1/(1 + Real.sqrt ((Fintype.card V:ℝ)-1)) ∧
    (w o = 1/(1 + Real.sqrt ((Fintype.card V:ℝ)-1)) ↔ G = SimpleGraph.starGraph o) := by sorry

theorem broomShare {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (x : ℝ) (w : V → ℝ)
    (E : UnitMass G x w) (hn : 9 ≤ Fintype.card V) (o : V)
    (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ (Fintype.card V - 6)) :
    w o ≤ 1/pathCost (Fintype.card V-6) μ ∧
    (w o = 1/pathCost (Fintype.card V-6) μ ↔ RootBroom G o (Fintype.card V-6)) := by sorry

theorem starDeficit {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 3 ≤ Fintype.card V) (hu : Fintype.card V ≤ 8) :
    (∑ v, (1-w v)) ≤ (Fintype.card V:ℝ) - (1 + Real.sqrt ((Fintype.card V:ℝ)-1)) ∧
    ((∑ v, (1-w v)) = (Fintype.card V:ℝ) - (1 + Real.sqrt ((Fintype.card V:ℝ)-1)) ↔
      G = SimpleGraph.starGraph o) := by sorry

theorem broomDeficit {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ)
    (E : Peak G o x w) (hn : 9 ≤ Fintype.card V)
    (μ : ℝ) (hm : 2 ≤ μ) (he : μ = 5/μ + pathRatio μ (Fintype.card V - 6)) :
    (∑ v, (1-w v)) ≤ (Fintype.card V:ℝ) - pathCost (Fintype.card V-6) μ ∧
    ((∑ v, (1-w v)) = (Fintype.card V:ℝ) - pathCost (Fintype.card V-6) μ ↔
      RootBroom G o (Fintype.card V-6)) := by sorry

theorem radiusStability (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (n d : ℕ) (x S : ℝ), RootData n d x S →
      N ≤ n → S ≤ 4 + δ → |x - 5/2| < ε := by sorry

theorem firstForkGap {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w)
    (L : Finset V) (p : ℕ → V) (i : ℕ) (F : FirstFork G o L p i)
    (hx : |x - 5/2| < 1/1000) : 4 + w (p i)/16 < ∑ v, w v := by sorry

theorem forkStability (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w)
      (_hn : N ≤ Fintype.card V) (_hS : ∑ v, w v ≤ 4 + δ),
      |x - 5/2| < ε ∧ (RootBroom G o (Fintype.card V - 6) ∨
        ∃ L p i, k ≤ i ∧ FirstFork G o L p i) := by sorry

theorem peakStability (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (R N : ℕ) (δ : ℝ), k ≤ R ∧ 0 < δ ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w)
      (_hn : N ≤ Fintype.card V) (_hS : ∑ v, w v ≤ 4 + δ),
      |x - 5/2| < ε ∧ ∃ L p, BroomPrefix G o L p (R+1) ∧
        (∑ v ∈ L, |w v - 2/5|) + (∑ j ∈ range (R+1), |w (p j) - (1/2:ℝ)^j|) +
        (∑ v ∈ univ \ (L ∪ (range (R+1)).image p), w v) + (1/2:ℝ)^R < ε := by sorry

theorem eventualBroom :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w) (_hn : N ≤ Fintype.card V),
      (∑ v, w v ≤ 4 ↔ RootBroom G o (Fintype.card V - 6)) := by sorry

theorem otherForkBound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w)
    (L : Finset V) (p : ℕ → V) (i : ℕ) (F : FirstFork G o L p i)
    (hi : 12 ≤ i) (hx : |x - 5/2| < 1/1000)
    (h : ¬ RootFork G o (Fintype.card V - 8)) :
    4 + 128 / 2 ^ Fintype.card V < ∑ v, w v := by sorry

theorem forkCost {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w)
    (i : ℕ) (F : RootFork G o i) :
    5/2 < x ∧ (∑ v, w v) < 4 + 128 / 2 ^ Fintype.card V := by sorry

theorem forkAttainment (i : ℕ) (hi : 2 ≤ i) :
    Fintype.card (Fin 7 ⊕ Fin (i+1)) = i+8 ∧ (forkGraph i).Connected ∧
    RootFork (forkGraph i) (.inr 0) i ∧
    ∃ (x : ℝ) (w : Fin 7 ⊕ Fin (i+1) → ℝ), Peak (forkGraph i) (.inr 0) x w := by sorry

theorem forkLimit :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (o : V) (x : ℝ) (w : V → ℝ)
      (_E : Peak G o x w) (i : ℕ) (_F : RootFork G o i) (_hn : N ≤ Fintype.card V),
      |2 ^ Fintype.card V * ((∑ v, w v) - 4) - 128| < ε := by sorry

theorem forkInterval {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : G.Connected) (o : V) (x : ℝ) (w : V → ℝ) (E : Peak G o x w)
    (hn : 64 ≤ Fintype.card V) :
    ((∑ j, w j) ≤ 4 ↔ RootBroom G o (Fintype.card V-6)) ∧
    (4 < ∑ j, w j ∧ (∑ j, w j) ≤ 4 + 128 / 2 ^ Fintype.card V ↔
      RootFork G o (Fintype.card V-8)) := by sorry

theorem secondExtremum :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w) (_hn : N ≤ Fintype.card V),
      (4 < ∑ v, w v ∧ (∑ v, w v) ≤ 4 + 128 / 2 ^ Fintype.card V ↔
        RootFork G o (Fintype.card V - 8)) := by sorry

theorem runnerUp :
    ∃ N : ℕ, ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (_C : G.Connected)
      (o : V) (x : ℝ) (w : V → ℝ) (_E : Peak G o x w)
      (H : SimpleGraph W) [DecidableRel H.Adj] (a : W) (y : ℝ) (v : W → ℝ)
      (_P : Peak H a y v) (_n : Fintype.card W = Fintype.card V)
      (_hn : N ≤ Fintype.card V) (_F : RootFork H a (Fintype.card W - 8)),
      ((∑ j, v j) ≤ (∑ j, w j) ↔ ¬ RootBroom G o (Fintype.card V - 6)) ∧
      ((∑ j, v j) = (∑ j, w j) ↔ RootFork G o (Fintype.card V - 8)) := by sorry

end BroomChallenge
