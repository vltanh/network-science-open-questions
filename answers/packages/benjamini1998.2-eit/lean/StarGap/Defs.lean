module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace StarGap

/-- Weight of a particular star configuration with a open and b closed ports. -/
def weight (a b : ℕ) (r s : ℝ) : ℝ := r^a * (1-r)^b - s * (-1)^a

/-- Total mass with a ports forced open, b forced closed and n free. -/
def cyl (a b n : ℕ) (r s : ℝ) : ℝ :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * weight (a+k) (b+(n-k)) r s

/-- Inclusion and exclusion for hitting the source and target groups. -/
def joinMass (a b c : ℕ) (r s : ℝ) : ℝ :=
  1 - cyl 0 a (b+c) r s - cyl 0 b (a+c) r s + cyl 0 (a+b) c r s

/-- Weighted mixture of normalized path indicators. -/
def mix {I Ω : Type} [Fintype I] (μ : I → ℝ) (Y : I → Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i, μ i * Y i x

section Incidence

variable {V B I C Ω : Type}

/-- The real indicator of a proposition. -/
def hit (P : Prop) : ℝ := if P then 1 else 0

/-- Mass assigned to a specified set of open ports by independent sampling. -/
def atom (U : Finset V) (t : ℝ) (S : Finset V) : ℝ :=
  t ^ #S * (1 - t) ^ (#U - #S)

/-- The triples containing a specified pair. -/
def fan (U e : Finset V) : Finset (Finset V) :=
  (U.powersetCard 3).filter (e ⊆ ·)

/-- Increment of the square-root density on a nonempty star state. -/
def shift (U : Finset V) (t : ℝ) (h : Finset V → ℝ) (S : Finset V) : ℝ :=
  (if #S = 3 then h S else 0) -
    (if #S = 2 then t / (1 - t) * ∑ F ∈ fan U S, h F else 0)

/-- Mass at the empty set balances all the nonempty weights. -/
def tilted (U : Finset V) (t : ℝ) (h : Finset V → ℝ) (S : Finset V) : ℝ :=
  atom U t S * (1 + shift U t h S)^2 +
    if S = ∅ then 1 - ∑ F ∈ U.powerset, atom U t F * (1 + shift U t h F)^2 else 0

/-- Variable of a path using either no ports or a prescribed pair. -/
def localVar (U : Finset V) (t : ℝ) (h : Finset V → ℝ) (e S : Finset V) : ℝ :=
  if e = ∅ then 1 else hit (e ⊆ S) / (t^2 * (1 + shift U t h S))

def traversal (U e : Finset V) : Prop := e ⊆ U ∧ (e = ∅ ∨ #e = 2)

/-- Acceptance of a star is monotone under adding ports. -/
def increasing (P : Finset V → Prop) : Prop :=
  ∀ ⦃e F⦄, e ⊆ F → P e → P F

def goodPairs (U : Finset V) (P : Finset V → Prop) : Finset (Finset V) :=
  (U.powersetCard 2).filter P

def multiplicity (U : Finset V) (P : Finset V → Prop) (F : Finset V) : ℕ :=
  #((goodPairs U P).filter (· ⊆ F))

def eventMass (S : Finset Ω) (w : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ x ∈ S, w x * hit (E x)

/-- Exponential moment of the common-edge count with signed weights. -/
def energy [Fintype I] (a : I → ℝ) (T : ℝ) (count : I → I → ℕ) : ℝ :=
  ∑ i, ∑ j, a i * a j * (T⁻¹)^count i j

/-- The kernel of an overlap of pieces with individual factors. -/
def overlapCost (parts : I → Finset C) (price : C → ℝ) (i j : I) : ℝ :=
  ∏ c ∈ parts i ∩ parts j, price c

/-- State space of independent stars. The port type can be infinite. -/
def states [Fintype B] (U : B → Finset V) : Finset (B → Finset V) :=
  Fintype.piFinset fun x => (U x).powerset

def likelihood [Fintype B] (w : B → Finset V → ℝ) (X : B → Finset V) : ℝ :=
  ∏ x, w x (X x)

def expectation [Fintype B] (U : B → Finset V) (w : B → Finset V → ℝ)
    (f : (B → Finset V) → ℝ) : ℝ :=
  ∑ X ∈ states U, likelihood w X * f X

/-- A union of components for a graph in which each open star joins its ports. -/
def saturated (X : B → Finset V) (A : V → Prop) : Prop :=
  ∀ x, ∀ u ∈ X x, ∀ v ∈ X x, A u → A v

/-- Connection of the two terminal sets, expressed by the absence of a separating cut. -/
def crosses (A Z : V → Prop) (X : B → Finset V) : Prop :=
  ∀ W, saturated X W → (∀ u, A u → W u) → ∃ v, Z v ∧ W v

def reach (A : V → Prop) (X : B → Finset V) (v : V) : Prop :=
  ∀ W, saturated X W → (∀ u, A u → W u) → W v

/-- A square between two ports shares a further star. A terminal port suffices as well. -/
def squareCondition (U : B → Finset V) (A Z : V → Prop) : Prop :=
  ∀ x, ∀ w ∈ U x, ∀ z ∈ U x, w ≠ z →
    ∃ y ∈ U x, y ≠ w ∧ y ≠ z ∧
      (A y ∨ Z y ∨ ∃ u, u ≠ x ∧ w ∈ U u ∧ y ∈ U u)

/-- Probability of connection for independently sampled incidences. -/
def connectProb [Fintype B] (U : B → Finset V) (A Z : V → Prop) (r : ℝ) : ℝ :=
  expectation U (fun x => atom (U x) r) fun X => hit (crosses A Z X)

/-- A path trace uses a pair of ports at each visited star and crosses every separating cut. -/
def trace (U : B → Finset V) (A Z : V → Prop) (P : B → Finset V) : Prop :=
  crosses A Z P ∧ ∀ x, traversal (U x) (P x)

/-- Extra edges can represent terminal bonds. -/
def contacts [Fintype B] (P : I → B → Finset V) (extra : I → Finset C)
    (i j : I) : ℕ := (∑ x, #(P i x ∩ P j x)) + #(extra i ∩ extra j)

/-- Uniform finite obstruction in the one-port model with open terminal stars. -/
def squareBound (D : ℕ) (r t : ℝ) : Prop :=
  ∀ {V B I C : Type} [Fintype B] [Fintype I] (U : B → Finset V) (A Z : V → Prop),
  (∀ x, 3 ≤ #(U x) ∧ #(U x) ≤ D) → squareCondition U A Z →
  ∀ (P : I → B → Finset V) (extra : I → Finset C) (a : I → ℝ),
  (∀ i, trace U A Z (P i)) → ∑ i, a i = 1 →
  1 ≤ connectProb U A Z r * energy a t (contacts P extra)


/-- Source ports in R and exit bonds in Z are sampled independently of the internal stars.
The map f gives the endpoint of each exit bond. -/
def terminalProb [Fintype B] (U : B → Finset V) (R : Finset V) (Z : Finset C)
    (f : C → V) (r : ℝ) : ℝ :=
  expectation U (fun x => atom (U x) r) fun X =>
    ∑ S ∈ R.powerset, atom R r S *
      ∑ F ∈ Z.powerset, atom Z r F * hit (crosses (· ∈ S) (· ∈ F.image f) X)

/-- Exponential decay of the upper tail in a finite law. -/
def tailControl [Fintype I] (a : I → ℝ) (count : I → I → ℕ) (θ K : ℝ) : Prop :=
  ∀ k : ℕ, (∑ i, ∑ j, a i * a j * hit (k ≤ count i j)) ≤ K * θ^k

section Cayley

variable {G : Type} [AddCommGroup G]

/-- White neighbors of a black vertex in the bipartite double cover. -/
def neighbors (N : Finset G) (x : G) : Finset G := N.image (x + ·)

/-- Stars in a finite set of black vertices away from the source. -/
def region (N Λ : Finset G) : Λ → Finset G := fun x => neighbors N x.val

/-- An exit bond goes from a white vertex to an exterior black vertex.
The pair records its white endpoint and its direction from black to white. -/
def exits (N Λ : Finset G) : Finset (G × G) :=
  (((N ∪ Λ.biUnion (neighbors N)) ×ˢ N).filter fun e =>
    e.1 - e.2 ≠ 0 ∧ e.1 - e.2 ∉ Λ)

/-- Finite-volume bond probability in a bipartite Cayley graph. -/
def regionProb (N Λ : Finset G) (r : ℝ) : ℝ :=
  terminalProb (region N Λ) N (exits N Λ) Prod.fst r

/-- A trace from the root to the first exterior black vertex, omitting terminal bonds. -/
def regionTrace (N Λ : Finset G) (P : Λ → Finset G) : Prop :=
  trace (region N Λ) (· ∈ N) (· ∈ (exits N Λ).image Prod.fst) P

end Cayley

end Incidence

section Path

open MeasureTheory

variable {G Ω : Type} [AddCommGroup G]

/-- The finite-region definition of the critical probability in the component of
the origin of the double cover. The default in the absence of percolation is one. -/
def pBond (N : Finset G) : ℝ :=
  sInf (insert (1:ℝ) {r : ℝ | 0 < r ∧ r < 1 ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ Λ : Finset G, 0 ∉ Λ → ε ≤ regionProb N Λ r})

/-- Paths may repeat edges and vertices. It suffices that their range is infinite. -/
def escapes (N : Finset G) (x : ℕ → G) : Prop :=
  x 0 = 0 ∧ (∀ n, x (n+1) - x n ∈ N) ∧ ∀ S : Finset G, ∃ n, x n ∉ S

def usesEdge (x : ℕ → G) (e : Sym2 G) : Prop := ∃ n, s(x n, x (n+1)) = e

/-- At least k distinct common unoriented edges. -/
def shared (X : Ω → ℕ → G) (k : ℕ) : Set (Ω × Ω) :=
  {z | ∃ F : Finset (Sym2 G), k ≤ #F ∧
    ∀ e ∈ F, usesEdge (X z.1) e ∧ usesEdge (X z.2) e}

/-- Measurable sampling and exponential intersection tails for independent copies. -/
def pathLaw [MeasurableSpace Ω] (μ : Measure Ω) (N : Finset G)
    (X : Ω → ℕ → G) (θ K : ℝ) : Prop :=
  (∀ ω, escapes N (X ω)) ∧
  (∀ n y, MeasurableSet {ω | X ω n = y}) ∧
  (∀ k : ℕ, (μ.prod μ).real (shared X k) ≤ K * θ^k)

/-- Optimal rate, allowing arbitrary probability spaces and paths of infinite range. -/
def pEIT (N : Finset G) : ℝ :=
  sInf (insert (1:ℝ) {θ : ℝ | 0 < θ ∧ θ < 1 ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X : Ω → ℕ → G) (K : ℝ), 0 < K ∧ pathLaw μ N X θ K})

/-- Standard generators of the integer lattice. -/
def latticeSteps (d : ℕ) : Finset (Fin d → ℤ) :=
  let dirs := univ.image (fun i : Fin d => Pi.single i (1:ℤ))
  dirs ∪ dirs.image Neg.neg

/-- The observed interior incidences of a path, with black endpoints selected by C. -/
def observed (N Λ : Finset G) (C : G → Prop) (x : ℕ → G) : Λ → Finset G :=
  fun u => (region N Λ u).filter (fun v => C u.val ∧ usesEdge x s(u.val,v))

end Path

section Quant

variable {V B Ω : Type}

/-- Connecting triples. -/
def triples (U : Finset V) (P : Finset V → Prop) :=
  (U.powersetCard 3).filter P

/-- A triple offering two ways to connect. -/
def doubleTriples (U : Finset V) (P : Finset V → Prop) :=
  (triples U P).filter (fun F => multiplicity U P F = 2)

/-- The multiplicities that occur when a star has two disjoint colors. -/
def colors (U : Finset V) (P : Finset V → Prop) : Prop :=
  increasing P ∧ ¬ P ∅ ∧
  ∀ F ∈ triples U P, multiplicity U P F = 1 ∨ multiplicity U P F = 2

def linkedTilt (D ξ : ℝ) (links : Finset (Finset V)) (F : Finset V) : ℝ :=
  ξ / D + ξ * hit (F ∈ links)

/-- Total starting weight, with multiplicity, sent to an image of a local repair. -/
def preimageWeight (S : Finset Ω) (w : Ω → ℝ) (choices : Ω → Finset V)
    (repair : Ω → V → Ω) (z : Ω) : ℝ :=
  ∑ x ∈ S, w x * ∑ y ∈ choices x, hit (repair x y = z)

/-- Average over initial exterior data and an independent set of conditional stars. -/
def twoStage [Fintype B] (S : Finset Ω) (w : Ω → ℝ) (U : B → Finset V)
    (W : Ω → B → Finset V → ℝ) (f : Ω → (B → Finset V) → ℝ) : ℝ :=
  ∑ x ∈ S, w x * expectation U (W x) (f x)

end Quant

section Six

variable {B V I C : Type}

/-- Eligible third neighbors for an ordered pair in the finite square condition. -/
def eligible (U : B → Finset V) (A Z : V → Prop) (x : B) (w z : V) :=
  (U x).filter (fun y => y ≠ w ∧ y ≠ z ∧
    (A y ∨ Z y ∨ ∃ u, u ≠ x ∧ w ∈ U u ∧ y ∈ U u))

def severalSquares (U : B → Finset V) (A Z : V → Prop) : Prop :=
  ∀ x, ∀ w ∈ U x, ∀ z ∈ U x, w ≠ z → 3 ≤ #(eligible U A Z x w z)

/-- Finite signed bound specialized to stars of degree six. -/
def sixBound (r t : ℝ) : Prop :=
  ∀ {V B I C : Type} [Fintype B] [Fintype I] (U : B → Finset V) (A Z : V → Prop),
  (∀ x, #(U x) = 6) → severalSquares U A Z →
  ∀ (P : I → B → Finset V) (extra : I → Finset C) (a : I → ℝ),
  (∀ i, trace U A Z (P i)) → ∑ i, a i = 1 →
  1 ≤ connectProb U A Z r * energy a t (contacts P extra)

/-- Number of connecting pairs, counted only when the empty state is disconnected. -/
def pairCount (U : Finset V) (P : Finset V → Prop) : ℝ :=
  if P ∅ then 0 else #(goodPairs U P)

/-- Incidences of connecting pairs in triples with more than one such pair. -/
def markedCount (U : Finset V) (P : Finset V → Prop) : ℝ :=
  if P ∅ then 0 else
    ∑ e ∈ goodPairs U P, ∑ F ∈ fan U e, hit (2 ≤ multiplicity U P F)

def patchRatio (t : ℝ) : ℝ := if t ≤ 3/10 then 9/10 else 7/10

def stepGap : ℝ := 1/1000000

end Six

section Contact

variable {B R M E Ω : Type}

/-- A finite sample of long blocks and the bridges between them. -/
abbrev BlockSample (B R : Type) (n : ℕ) :=
  (Fin (n+1) → B) × (Fin n → R)

/-- A finite law conditioned on an event of positive probability. -/
def conditioned (S : Finset Ω) (w : Ω → ℝ) (A : Ω → Prop) (x : Ω) : ℝ :=
  w x * hit (A x) / eventMass S w A

/-- Ambient sample space. The restrictions on the increments enter through the weights. -/
def blockSpace (n : ℕ) (U : Finset B) (V : Finset R) : Finset (BlockSample B R n) :=
  (Fintype.piFinset fun _ : Fin (n+1) => U) ×ˢ (Fintype.piFinset fun _ : Fin n => V)

/-- Condition the long blocks independently. Given the blocks, condition each bridge
on acceptance by its two adjacent blocks. -/
def blockLaw (n : ℕ) (U : Finset B) (V : Finset R) (b : B → ℝ) (r : R → ℝ)
    (good : B → Prop) (accept : B → B → R → Prop) (ω : BlockSample B R n) : ℝ :=
  (∏ i, conditioned U b good (ω.1 i)) *
    ∏ i, conditioned V r (accept (ω.1 i.castSucc) (ω.1 i.succ)) (ω.2 i)

/-- The mark at an earlier time is listed before a mark at a later time. -/
def orderedCost (K : M → M → ℝ) : (M → ℝ) → List M → ℝ
  | _, [] => 1
  | f, m :: L => f m * orderedCost K (K m) L

/-- The first mark has weight f. Each later mark has the transition weight K
from the previous mark. -/
def markCost [LinearOrder M] (f : M → ℝ) (K : M → M → ℝ) (A : Finset M) : ℝ :=
  orderedCost K f (A.sort (· ≤ ·))

/-- Simultaneous occurrence of marks in a prescribed finite list. -/
def allMarked (mark : Ω → M → Prop) (S : Finset M) (ω : Ω) : Prop :=
  ∀ m ∈ S, mark ω m

def marked (mark : Ω → M → Prop) (A : Finset M) (ω : Ω) : Finset M :=
  A.filter (mark ω)

/-- Every common unoriented edge is named by exactly one realized mark. -/
def describes (A : Finset M) (mark : Ω → M → Prop) (edge : M → E)
    (P : Finset E) (Q : Ω → Finset E) (ω : Ω) : Prop :=
  (marked mark A ω).image edge = P ∩ Q ω ∧ Set.InjOn edge ↑(marked mark A ω)

/-- Joint contact estimates for a finite path sample. -/
def contactBound [LinearOrder M] (S : Finset Ω) (w : Ω → ℝ)
    (A : Finset M) (mark : Ω → M → Prop) (f : M → ℝ) (K : M → M → ℝ) : Prop :=
  ∀ L ∈ A.powerset, eventMass S w (allMarked mark L) ≤ markCost f K L

/-- Uniform control of the first-contact and transition row sums. -/
def rowBound (A : Finset M) (f : M → ℝ) (K : M → M → ℝ) (F L : ℝ) : Prop :=
  (∀ m ∈ A, 0 ≤ f m) ∧ (∀ m ∈ A, ∀ m' ∈ A, 0 ≤ K m m') ∧
  (∑ m ∈ A, f m) ≤ F ∧ ∀ m ∈ A, (∑ m' ∈ A, K m m') ≤ L

end Contact

section Cycle

variable {E Ω : Type}

/-- Signed mass on isolated cycle configurations. -/
def parity (C S : Finset E) : ℝ := (-1) ^ (#C - #S)

/-- On the event Q T, precisely the edges in T are open on the cycle and
all other incident edges of the block are closed. -/
def cycleScore (C : Finset E) (S : Finset Ω) (w : Ω → ℝ) (Q : Finset E → Ω → Prop)
    (x : Ω) : ℝ :=
  ∑ T ∈ C.powerset, parity C T * hit (Q T x) / eventMass S w (Q T)

/-- Presence of a simple nonempty traversal when a cycle is isolated. -/
def cyclePath (C : Finset E) (S : Finset Ω) (Q : Finset E → Ω → Prop)
    (P : Ω → Prop) : Prop :=
  (∀ T ∈ C.powerset, ∀ x ∈ S, Q T x → ¬ P x) ∨
    ∃ F : Finset E, F.Nonempty ∧ F ⊂ C ∧
      ∀ T ∈ C.powerset, ∀ x ∈ S, Q T x → (P x ↔ F ⊆ T)

/-- Connection to another cycle vertex when the cycle is isolated. -/
def cycleExit (C : Finset E) (S : Finset Ω) (Q : Finset E → Ω → Prop)
    (A : Ω → Prop) : Prop :=
  ∃ F G : Finset E, F ⊂ C ∧ G ⊂ C ∧ F ∪ G = C ∧
    ∀ T ∈ C.powerset, ∀ x ∈ S, Q T x → (A x ↔ F ⊆ T ∨ G ⊆ T)

/-- The correction for normalization is supported on the isolated entrance. -/
def squareTilt (S : Finset Ω) (w H : Ω → ℝ) (A : Ω → Prop) (ε : ℝ) (x : Ω) : ℝ :=
  w x * ((1+ε*H x)^2 -
    ε^2 * (∑ y ∈ S, w y * (H y)^2) * hit (A x) / eventMass S w A)

/-- Change of an open-path indicator paired with the square tilt. -/
def reweight (H : Ω → ℝ) (ε : ℝ) (P : Ω → Prop) (x : Ω) : ℝ :=
  hit (P x) / (1+ε*H x)

end Cycle

end StarGap
-- END SHARED DEFINITIONS
