module

public import StarGap.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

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

end StarGap
