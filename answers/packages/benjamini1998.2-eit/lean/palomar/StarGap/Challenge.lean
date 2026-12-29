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

/-!
# Exponential intersection tails above the bond percolation threshold

The rate is the infimum over independent copies of a path sampled from a
probability space. Repetitions are allowed. A path need only have infinite range.
The event at level k requires k distinct common unordered edges. The percolation
threshold uses the probability of reaching the black exterior of a finite region
in the bipartite cover. On the integer lattice the even coordinate sums are black.

The strict lattice gap assumes the standard nontriviality of the bond threshold.
The explicit bound in dimension three uses the counting lower bound and the
planar upper bound of the Harris–Kesten theorem. The finite signed inequalities
apply at the specified parameters independently of these threshold facts.

The local moment, repair, cycle and contact estimates are finite identities and
inequalities. The quantitative statements name the incidence counts and contact
hypotheses they require. The parity comparison applies to nonnegative mixtures.
-/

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

open StarGap MeasureTheory

namespace StarGapChallenge

/-- Thin a crossing to a trace of pairs without adding an incidence. -/
theorem thinTrace {B V : Type} [Fintype B] (U X : B → Finset V) (A Z : V → Prop)
    (h : crosses A Z X) (hx : ∀ b, X b ⊆ U b) :
    ∃ P, trace U A Z P ∧ ∀ b, P b ⊆ X b := by sorry

/-- A path of infinite range from the root crosses every finite interior. -/
theorem pathCrosses {G : Type} [AddCommGroup G] (N Λ : Finset G)
    (hsym : ∀ d ∈ N, -d ∈ N)
    (C : G → Prop) (hc : C 0) (hflip : ∀ u, ∀ d ∈ N, C (u+d) ↔ ¬ C u)
    (x : ℕ → G) (hx : escapes N x) :
    crosses (· ∈ N) (· ∈ (exits N Λ).image Prod.fst) (observed N Λ C x) := by sorry

/-- The critical bond probability is strictly below every attainable intersection
rate, with a uniform gap. The coloring identifies the root component of the cover. -/
theorem criticalGap {G : Type} [AddCommGroup G] (N : Finset G)
    (hN : 4 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N)
    (C : G → Prop) (hc : C 0) (hflip : ∀ u, ∀ d ∈ N, C (u+d) ↔ ¬ C u)
    (hp : 0 < pBond N) (hp' : pBond N < 1) :
    pBond N < pEIT N := by sorry

/-- Strict separation on the nearest-neighbor integer lattice, given
nontriviality of its bond threshold. -/
theorem latticeGap (d : ℕ) (hd : 2 ≤ d)
    (hp : 0 < pBond (latticeSteps d)) (hp' : pBond (latticeSteps d) < 1) :
    pBond (latticeSteps d) < pEIT (latticeSteps d) := by sorry

/-- Thinning the t-product law to the r-product law bounds the cost of an
increase in the independent parameter when pairs witness the event. -/
theorem pairIncrease {V : Type} (U : Finset V) (P : Finset V → Prop)
    (hp : increasing P)
    (he : ∀ F ∈ U.powerset, ¬ P ∅ → P F → ∃ e ∈ goodPairs U P, e ⊆ F)
    (r t : ℝ) (hr : 0 < r) (hrt : r ≤ t) (ht : t < 1) :
    eventMass U.powerset (atom U t) P - eventMass U.powerset (atom U r) P ≤
      2 * t * (t-r) * pairCount U P := by sorry

/-- Bound the probability cost of forcing at most two prescribed ports. -/
theorem localRepair {V : Type} (U H : Finset V) (hH : #H ≤ 2)
    (w : Finset V → ℝ) (r c L : ℝ) (hr : 0 < r) (hr' : r < 1)
    (hc : 0 < c) (hl : 0 < L)
    (hw : ∀ S ∈ U.powerset, c * L * atom U r S ≤ w S ∧ w S ≤ L * atom U r S)
    (A Z : Finset V → Prop)
    (ha : ∀ S ∈ U.powerset, A S → ∃ T ∈ U.powerset, Z T ∧ S ⊆ T ∧ T ⊆ S ∪ H) :
    c * r^2 * eventMass U.powerset w A ≤ eventMass U.powerset w Z := by sorry

/-- Numerical switch on six-port systems with at least three eligible squares. -/
theorem sixSwitch (p : ℝ) (hp : 1/5 ≤ p) (hp' : p ≤ 1/2) :
    sixBound (p-stepGap) (p+stepGap) := by sorry

/-- Explicit signed bound in dimension three, including source and exit bonds. -/
theorem threeSigned (p : ℝ) (hp : 1/5 ≤ p) (hp' : p ≤ 1/2)
    (Λ : Finset (Fin 3 → ℤ)) (hΛ : 0 ∉ Λ)
    {I C : Type} [Fintype I] (P : I → Λ → Finset (Fin 3 → ℤ))
    (extra : I → Finset C) (a : I → ℝ)
    (hP : ∀ i, regionTrace (latticeSteps 3) Λ (P i)) (ha : ∑ i, a i = 1) :
    (p-stepGap)^2 ≤ regionProb (latticeSteps 3) Λ (p-stepGap) *
      energy a (p+stepGap) (contacts P extra) := by sorry

/-- Explicit gap given the counting lower bound and the planar upper bound. -/
theorem threeGap (hp : 1/5 ≤ pBond (latticeSteps 3)) (hp' : pBond (latticeSteps 3) ≤ 1/2) :
    pBond (latticeSteps 3) + 1/1000000 ≤ pEIT (latticeSteps 3) := by sorry

/-- Probability of opening a prescribed subset under the independent law. -/
theorem atomCylinder {V : Type} (U e : Finset V) (t : ℝ) (he : e ⊆ U) :
    (∑ S ∈ U.powerset, atom U t S * hit (e ⊆ S)) = t ^ #e := by sorry

/-- Normalization and the exact first and mixed moments in Lemma `lem:gram`. -/
theorem starGram {V : Type} (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : 0 < t) (ht' : t < 1)
    (hs : ∀ S ∈ U.powerset, 0 < 1 + shift U t h S)
    (e f : Finset V) (he : traversal U e) (hf : traversal U f) :
    (∑ S ∈ U.powerset, tilted U t h S) = 1 ∧
    (∑ S ∈ U.powerset, tilted U t h S * localVar U t h e S) = 1 ∧
    (∑ S ∈ U.powerset, tilted U t h S *
      (localVar U t h e S * localVar U t h f S)) = (t⁻¹)^#(e ∩ f) := by sorry

/-- Exact connection change for any increasing event false on the empty set.
See `eq:delta`. -/
theorem starDelta {V : Type} (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : t < 1)
    (P : Finset V → Prop) (hp : increasing P) (h0 : ¬ P ∅) :
    eventMass U.powerset (tilted U t h) P - eventMass U.powerset (atom U t) P =
      t^3 * (1-t)^(#U-3) *
      ((∑ F ∈ (U.powersetCard 3).filter P,
          (-2 * ((multiplicity U P F : ℝ) - 1) * h F + (h F)^2)) +
        t / (1-t) * ∑ e ∈ goodPairs U P, (∑ F ∈ fan U e, h F)^2) := by sorry

/-- Exact signed second moment comparison for arbitrary shared pieces.
See `lem:transfer`. -/
theorem signedTransfer {Ω I C : Type} [Fintype I] (S : Finset Ω)
    (w : Ω → ℝ) (A : Ω → Prop) (a : I → ℝ) (Y : I → Ω → ℝ)
    (parts : I → Finset C) (len : C → ℕ) (price : C → ℝ) (T : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (ha : ∑ i, a i = 1)
    (hmean : ∀ i, ∑ x ∈ S, w x * Y i x = 1)
    (hjoint : ∀ i j, ∑ x ∈ S, w x * (Y i x * Y j x) = overlapCost parts price i j)
    (hsupp : ∀ x ∈ S, ¬ A x → ∀ i, Y i x = 0)
    (ht : 0 < T) (hprice : ∀ c, 0 < price c * T ^ len c ∧ price c * T ^ len c ≤ 1) :
    1 ≤ eventMass S w A *
      energy a T (fun i j => ∑ c ∈ parts i ∩ parts j, len c) := by sorry

/-- A uniform strict comparison for the finite square condition. -/
theorem squareGap (D : ℕ) (p : ℝ) (hD : 3 ≤ D) (hp : 0 < p) (hp' : p < 1) :
    ∃ r t : ℝ, 0 < r ∧ r < p ∧ p < t ∧ t < 1 ∧ squareBound D r t := by sorry

/-- Endpoint sampling costs at most the two factors associated with a witness. -/
theorem restoreTerminals {V B C : Type} [Fintype B] (U : B → Finset V)
    (R : Finset V) (Z : Finset C) (f : C → V) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r^2 * connectProb U (· ∈ R) (· ∈ Z.image f) r ≤ terminalProb U R Z f r := by sorry

/-- Signed connection estimate on arbitrary finite regions of an abelian double cover. -/
theorem cayleyGap {G : Type} [AddCommGroup G] (N : Finset G)
    (hN : 4 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N) (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    ∃ r t : ℝ, 0 < r ∧ r < p ∧ p < t ∧ t < 1 ∧
      ∀ (Λ : Finset G), 0 ∉ Λ →
      ∀ {I C : Type} [Fintype I] (P : I → Λ → Finset G) (extra : I → Finset C) (a : I → ℝ),
      (∀ i, regionTrace N Λ (P i)) → ∑ i, a i = 1 →
      r^2 ≤ regionProb N Λ r * energy a t (contacts P extra) := by sorry

/-- For any rate below t and common multiplier, a finite region obstructs every law.
No consistency between the laws on different regions is required. -/
theorem cayleyTailGap {G : Type} [AddCommGroup G] (N : Finset G)
    (hN : 4 ≤ #N) (hsym : ∀ d ∈ N, -d ∈ N) (p : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hsub : ∀ r : ℝ, 0 < r → r < p → ∀ ε : ℝ, 0 < ε →
      ∃ Λ : Finset G, 0 ∉ Λ ∧ regionProb N Λ r < ε) :
    ∃ t : ℝ, p < t ∧ t < 1 ∧
      ∀ θ K : ℝ, 0 < θ → θ < t → 0 < K →
      ∃ Λ : Finset G, 0 ∉ Λ ∧
        ∀ {I C : Type} [Fintype I] (P : I → Λ → Finset G) (extra : I → Finset C)
        (a : I → ℝ), (∀ i, regionTrace N Λ (P i)) → (∀ i, 0 ≤ a i) → ∑ i, a i = 1 →
        ¬ tailControl a (contacts P extra) θ K := by sorry

/-- Upper bound after summing the squares over all connecting pairs. -/
theorem starLoss {V : Type} (U : Finset V) (t : ℝ) (h : Finset V → ℝ)
    (hm : 3 ≤ #U) (ht : 0 < t) (ht' : t < 1) (P : Finset V → Prop) (hp : colors U P) :
    eventMass U.powerset (tilted U t h) P - eventMass U.powerset (atom U t) P ≤
      t^3 * (1-t)^(#U-3) *
        (-2 * (∑ F ∈ doubleTriples U P, h F) +
          (1 + 2 * (↑(#U-2) : ℝ) * (t / (1-t))) * ∑ F ∈ triples U P, (h F)^2) := by sorry

/-- The exact constant-tilt identity with the number of double triples left explicit. -/
theorem constantDelta {V : Type} (U : Finset V) (t ε : ℝ)
    (hm : 3 ≤ #U) (ht : t < 1) (P : Finset V → Prop) (hp : colors U P) :
    let k := (↑(#U-2) : ℝ)
    eventMass U.powerset (tilted U t (fun _ => ε)) P - eventMass U.powerset (atom U t) P =
      t^3 * (1-t)^(#U-3) *
        (#(goodPairs U P) * k * (1 + k * (t / (1-t))) * ε^2 -
          #(doubleTriples U P) * (2*ε + ε^2)) := by sorry

/-- A larger tilt on linked triples produces a first-order saving at those triples. -/
theorem linkedDelta {V : Type} (U : Finset V) (t D ξ : ℝ) (hm : 3 ≤ #U)
    (hd : (#U : ℝ) ≤ D) (ht : 0 < t) (ht' : t < 1)
    (P : Finset V → Prop) (hp : colors U P)
    (links : Finset (Finset V)) (hl : links ⊆ doubleTriples U P) :
    eventMass U.powerset (tilted U t (linkedTilt D ξ links)) P -
      eventMass U.powerset (atom U t) P ≤ t^3 * (1-t)^(#U-3) *
        (-2 * (#(doubleTriples U P) * (ξ / D) + #links * ξ) +
          (1 + 2 * (↑(#U-2) : ℝ) * (t / (1-t))) *
          (2*ξ^2 * ((#(goodPairs U P) : ℝ) / D + #links))) := by sorry

/-- The repair inequality averaged over exteriors, given the weight bound
on marked preimages. M is the number of connecting pairs, J twice the number
of double triples and L the number of linked connecting triples. -/
theorem squareMass {Ω V : Type} (S : Finset Ω) (w : Ω → ℝ)
    (choices : Ω → Finset V) (repair : Ω → V → Ω)
    (M J L : Ω → ℝ) (D C : ℝ) (hd : 6 ≤ D) (hc : 0 ≤ C)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hj : ∀ x ∈ S, 0 ≤ J x) (hl : ∀ x ∈ S, 0 ≤ L x)
    (hsize : ∀ x ∈ S, (D-3) * (M x - J x) ≤ #(choices x))
    (hrepair : ∀ x ∈ S, ∀ y ∈ choices x, repair x y ∈ S)
    (himage : ∀ z ∈ S, preimageWeight S w choices repair z ≤
      w z * (C * D * J z + C * D^2 * L z)) :
    (∑ x ∈ S, w x * M x) ≤ (2*C+1) * ∑ x ∈ S, w x * (J x + D * L x) := by sorry


/-- A tilt depending on a first round of sampling leaves the entire mixed
moment unchanged, including factors from that first round. -/
theorem conditionalProduct {Ω B V : Type} [Fintype B]
    (S : Finset Ω) (w g k : Ω → ℝ) (U : B → Finset V) (t : ℝ)
    (h : Ω → B → Finset V → ℝ)
    (hm : ∀ x, 3 ≤ #(U x)) (ht : 0 < t) (ht' : t < 1)
    (hs : ∀ z ∈ S, ∀ x, ∀ F ∈ (U x).powerset, 0 < 1 + shift (U x) t (h z x) F)
    (P Q : B → Finset V) (hP : ∀ x, traversal (U x) (P x))
    (hQ : ∀ x, traversal (U x) (Q x)) :
    let W := fun z x => tilted (U x) t (h z x)
    let Y := fun (R : B → Finset V) z (X : B → Finset V) =>
      ∏ x, localVar (U x) t (h z x) (R x) (X x)
    twoStage S w U W (fun z X => g z * Y P z X) = ∑ z ∈ S, w z * g z ∧
    twoStage S w U W (fun z X => g z * Y P z X * (k z * Y Q z X)) =
      (∑ z ∈ S, w z * (g z * k z)) * (t⁻¹)^(∑ x, #(P x ∩ Q x)) := by sorry

/-- A finite collection of independent good blocks with conditionally independent
accepted bridges is a probability law. -/
theorem blockLaw_total {B R : Type} (n : ℕ) (U : Finset B) (V : Finset R)
    (b : B → ℝ) (r : R → ℝ) (good : B → Prop) (accept : B → B → R → Prop)
    (hb : ∀ x ∈ U, 0 ≤ b x) (hr : ∀ y ∈ V, 0 ≤ r y)
    (hg : 0 < eventMass U b good)
    (ha : ∀ x ∈ U, ∀ y ∈ U, good x → good y → 0 < eventMass V r (accept x y)) :
    (∀ ω ∈ blockSpace n U V, 0 ≤ blockLaw n U V b r good accept ω) ∧
    ∑ ω ∈ blockSpace n U V, blockLaw n U V b r good accept ω = 1 := by sorry

/-- The binomial expansion of the intersection moment, indexed by all
prescribed sets of marks. See `eq:series`. -/
theorem contactExpansion {Ω M : Type} (S : Finset Ω) (w : Ω → ℝ) (A : Finset M)
    (mark : Ω → M → Prop) (z : ℝ) :
    (∑ ω ∈ S, w ω * (z+1)^#(marked mark A ω)) =
      ∑ L ∈ A.powerset, z^#L * eventMass S w (allMarked mark L) := by sorry

/-- Summing the transition weights over arbitrary increasing lists. -/
theorem rowSeries {M : Type} [LinearOrder M] (A : Finset M)
    (f : M → ℝ) (K : M → M → ℝ) (F L z : ℝ)
    (h : rowBound A f K F L) (hz : 0 ≤ z) (hc : z * L < 1) :
    (∑ J ∈ A.powerset, z^#J * markCost f K J) ≤ 1 + z * F / (1 - z * L) := by sorry

/-- A finite-horizon estimate for the sample of blocks and bridges, uniform in
the number of units when the row bounds are uniform. -/
theorem blockMoment {B R E M : Type} [LinearOrder M] (n : ℕ)
    (U : Finset B) (V : Finset R) (b : B → ℝ) (r : R → ℝ)
    (good : B → Prop) (accept : B → B → R → Prop)
    (hb : ∀ x ∈ U, 0 ≤ b x) (hr : ∀ y ∈ V, 0 ≤ r y)
    (hg : 0 < eventMass U b good)
    (ha : ∀ x ∈ U, ∀ y ∈ U, good x → good y → 0 < eventMass V r (accept x y))
    (A : Finset M) (mark : BlockSample B R n → M → Prop) (edge : M → E)
    (P : Finset E) (Q : BlockSample B R n → Finset E) (f : M → ℝ) (K : M → M → ℝ)
    (F L p : ℝ) (hp : 0 < p) (hp' : p < 1) (hc : (p⁻¹-1)*L < 1)
    (hrows : rowBound A f K F L)
    (he : ∀ ω ∈ blockSpace n U V, 0 < blockLaw n U V b r good accept ω →
      describes A mark edge P Q ω)
    (hj : contactBound (blockSpace n U V) (blockLaw n U V b r good accept) A mark f K) :
    (∑ ω ∈ blockSpace n U V, blockLaw n U V b r good accept ω * (p⁻¹)^#(P ∩ Q ω)) ≤
      1 + (p⁻¹-1) * F / (1 - (p⁻¹-1)*L) := by sorry

/-- Cubic error allowance in the row test with x = 1/(D-1). -/
theorem rowContraction (x e p L : ℝ) (hx : 0 < x) (he : 0 ≤ e)
    (hp : x+e ≤ p) (hp' : p < 1) (hl : L ≤ x+x^2+e) : (p⁻¹-1)*L < 1 := by sorry

theorem parityCover {E : Type} (C F : Finset E) (hF : F ⊆ C) :
    ∑ T ∈ C.powerset, parity C T * hit (F ⊆ T) = hit (F = C) := by sorry

/-- Simultaneous cycle variation for all nonempty path events and all exits.
Raw indicators keep their means and inner products under the reweighting. -/
theorem cycleVariation {E Ω : Type} (C : Finset E) (S : Finset Ω) (w : Ω → ℝ)
    (Q : Finset E → Ω → Prop) (hC : C.Nonempty)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hn : ∑ x ∈ S, w x = 1)
    (hq : ∀ T ∈ C.powerset, 0 < eventMass S w (Q T)) :
    let H := cycleScore C S w Q
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε →
      let W := squareTilt S w H (Q ∅) δ
      (∀ x ∈ S, 0 ≤ W x ∧ 0 < 1+δ*H x) ∧ (∑ x ∈ S, W x = 1) ∧
      (∀ P R : Ω → Prop, cyclePath C S Q P → cyclePath C S Q R →
        (∑ x ∈ S, W x * reweight H δ P x) = eventMass S w P ∧
        (∑ x ∈ S, W x * (reweight H δ P x * reweight H δ R x)) =
          eventMass S w (fun x => P x ∧ R x)) ∧
      (∀ A : Ω → Prop, cycleExit C S Q A → eventMass S W A ≤ eventMass S w A - δ) ∧
      (∀ A : Ω → Prop, (∀ T ∈ C.powerset, ∀ x ∈ S, Q T x → ¬ A x) →
        eventMass S W A = eventMass S w A) := by sorry

theorem atoms (a b d : ℕ) (r s h : ℝ) (ha : a+b ≤ d)
    (hh : 0 < h) (hr : h ≤ r) (hr' : h ≤ 1-r) (hs : 0 ≤ s) (hs' : s ≤ h^d / 2) :
    h^d / 2 ≤ weight a b r s := by sorry

theorem cylinder (a b n : ℕ) (r s : ℝ) :
    cyl a b n r s = r^a * (1-r)^b - if n = 0 then s * (-1)^a else 0 := by sorry

theorem ports (a b c : ℕ) (r s : ℝ) (ha : 0 < a) (hb : 0 < b) :
    joinMass a b c r s = (1-(1-r)^a) * (1-(1-r)^b) - if c = 0 then s else 0 := by sorry

theorem localBound (a b c : ℕ) (r t s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hr : 0 ≤ r) (ht : r ≤ t) (ht' : t ≤ 1) :
    joinMass a b c t s - joinMass a b c r 0 ≤
      ((a:ℝ)+b) * (t-r) - if c = 0 then s else 0 := by sorry

theorem comparison {I : Type} (A : Finset I) (w : I → ℝ) (a b c : I → ℕ)
    (r t s L D : ℝ) (hr : 0 ≤ r) (ht : r ≤ t) (ht' : t ≤ 1)
    (hs : 0 ≤ s) (hd : 0 ≤ D)
    (hw : ∀ i ∈ A, 0 ≤ w i) (hw' : ∑ i ∈ A, w i ≤ 1)
    (ha : ∀ i ∈ A, 0 < a i) (hb : ∀ i ∈ A, 0 < b i)
    (hD : ∀ i ∈ A, (a i : ℝ)+b i ≤ D)
    (hf : A.Nonempty → ∃ i ∈ A, c i = 0 ∧ L ≤ w i)
    (hl : D * (t-r) ≤ L * s) :
    ∑ i ∈ A, w i * joinMass (a i) (b i) (c i) t s ≤
      ∑ i ∈ A, w i * joinMass (a i) (b i) (c i) r 0 := by sorry

theorem cylinders {J : Type} (S : Finset J) (m n : J → ℕ) (r s : ℝ)
    (hs : 0 ≤ s) (hk : ∀ j ∈ S, m j ≤ 4)
    (hd : ∀ j ∈ S, 4 ≤ m j + n j)
    (hp : ∀ j ∈ S, 0 ≤ cyl (m j) 0 (n j) r s) :
    (∏ j ∈ S, cyl (m j) 0 (n j) r s) ≤ r^(∑ j ∈ S, m j) ∧
    ((∀ j ∈ S, m j < 4) → (∏ j ∈ S, cyl (m j) 0 (n j) r s) = r^(∑ j ∈ S, m j)) := by sorry

theorem overlap (r z : ℝ) (i j k e : ℕ) (hr : 0 < r) (hr' : r ≤ 1)
    (hz : z ≤ r ^ k) (he : i+j ≤ k+2*e) :
    z / (r^i * r^j) ≤ (1/(r^2))^e := by sorry

theorem mixture {I Ω : Type} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (μ : I → ℝ) (Y : I → Ω → ℝ) (K : I → I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hy : ∀ i, ∑ x, w x * Y i x = 1)
    (hk : ∀ i j, ∑ x, w x * (Y i x * Y j x) ≤ K i j) :
    (∑ x, w x * mix μ Y x) = 1 ∧
    (∑ x, w x * (mix μ Y x)^2) ≤ ∑ i, ∑ j, μ i * μ j * K i j := by sorry

theorem threshold {I Ω : Type} [Fintype I] [Fintype Ω]
    (w : Ω → ℝ) (μ : I → ℝ) (Y : I → Ω → ℝ) (K : I → I → ℝ)
    (A : Finset Ω) (C : ℝ) (P : ℕ → ℝ) (n : ℕ)
    (hw : ∀ x, 0 ≤ w x) (hμ : ∀ i, 0 ≤ μ i) (hn : ∑ i, μ i = 1)
    (hy : ∀ i, ∑ x, w x * Y i x = 1)
    (hk : ∀ i j, ∑ x, w x * (Y i x * Y j x) ≤ K i j)
    (ha : ∀ x ∉ A, ∀ i, Y i x = 0) (hc : 0 < C)
    (hc' : ∑ i, ∑ j, μ i * μ j * K i j ≤ C)
    (hp : ∑ x ∈ A, w x = P n) (hs : ∀ l < n, P (l+1) ≤ P l) :
    1 ≤ C * P 0 := by sorry

end StarGapChallenge
