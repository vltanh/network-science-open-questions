module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Labelled graph sampling and the likelihood of a regular target

Edges use increasing labels. At every legal draw one of the unused pairs is chosen
uniformly. Target completion equals the sum over orders with transition weights
given by residual degrees. Restricting the order to a final set gives exact
conditional means for the loops and the total forbidden count.

The interaction estimates count contacts, crossings and the cost of blocking edges.
Terminal bounds group residual sets by their degrees. A weighted simplicity bound
uses point exchanges to estimate the realization count and the edge interaction.
The connectedClique construction gives targets supporting the residual profiles.

The deterministic grid bounds compare order sums with the explicit regularCount.
No asymptotic enumeration law is needed for these finite estimates.
-/

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace EdgeOrders

/-- Point mass sum over an event. -/
def mass {V : Type} (p : V → ℝ) (A : Finset V) : ℝ := ∑ x ∈ A, p x

/-- Density difference for simultaneous swaps. -/
def mixed {V : Type} (σ τ : Equiv.Perm V) (w : V → ℝ) (x : V) : ℝ :=
  w x - w (σ x) - w (τ x) + w (σ (τ x))

/-- Sum the products of transition factors over all possible successive choices.
The order has length n and contains no repetitions. -/
def peel {E : Type} [DecidableEq E] (w : Finset E → E → ℝ) : ℕ → Finset E → ℝ
  | 0, _ => 1
  | k + 1, S => ∑ e ∈ S, w S e * peel w k (S.erase e)

/-- Sum over all orders of a given set, inserting an edge at each step. -/
def orderSum {E : Type} [DecidableEq E] (w : Finset E → E → ℝ) (S : Finset E) : ℝ :=
  peel w S.card S

/-- Number of unordered pairs of the remaining points. -/
def pairCount (t : ℕ) : ℝ := (t : ℝ) * (2 * (t : ℝ) - 1)

/-- Number of unrestricted pairings on twice q labelled points. -/
def pairings (q : ℕ) : ℝ := ∏ i ∈ range q, (2 * (i : ℝ) + 1)

/-- The factorial weight of a degree vector. -/
def degreeWeight {V : Type} [Fintype V] (j : V → ℕ) : ℝ :=
  ∏ v, (Nat.factorial (j v) : ℝ)

/-- Truncation of the degree generating function at the greatest possible degree. -/
def degreeSeries (q : ℕ) (z : ℝ) : ℝ :=
  ∑ j : Fin (q + 1), z ^ j.val / (Nat.factorial j.val : ℝ)^2

variable {V : Type}

/-- Edges of the undirected graph have their smaller endpoint first. -/
def simple [LinearOrder V] (G : Finset (V × V)) : Prop :=
  ∀ e ∈ G, e.1 < e.2

/-- Sites incident to the vertex. -/
def incident [DecidableEq V] (G : Finset (V × V)) (v : V) : Finset (V × V) :=
  G.filter (fun e => e.1 = v ∨ e.2 = v)

/-- Number of sites at a vertex. -/
def degree [DecidableEq V] (G : Finset (V × V)) (v : V) : ℕ := (incident G v).card

/-- Every vertex has the given degree. -/
def regular [DecidableEq V] (G : Finset (V × V)) (d : ℕ) : Prop := ∀ v, degree G v = d

/-- Number of point pairs on a specified vertex pair. -/
def ways [DecidableEq V] (S : Finset (V × V)) (e : V × V) : ℝ :=
  (degree S e.1 : ℝ) * (degree S e.2 : ℝ)

/-- The vertices meeting a remaining edge span a clique of the target. -/
def saturated [LinearOrder V] (G S : Finset (V × V)) : Prop :=
  ∀ e : V × V, e.1 < e.2 → 0 < degree S e.1 → 0 < degree S e.2 → e ∈ G

/-- Centred indicator of membership in the live edge set. -/
def residual [DecidableEq V] (S : Finset (V × V)) (p : ℝ) (e : V × V) : ℝ :=
  (if e ∈ S then 1 else 0) - p

/-- Sum of edge variables around a vertex. -/
def around [DecidableEq V] (G : Finset (V × V)) (y : V × V → ℝ) (v : V) : ℝ :=
  ∑ e ∈ incident G v, y e

/-- Sum of products over distinct incident pairs, by vertex expansion. -/
def adjacent [DecidableEq V] [Fintype V] (G : Finset (V × V)) (y : V × V → ℝ) : ℝ :=
  ((∑ v, (around G y v)^2) - 2 * ∑ e ∈ G, (y e)^2) / 2

/-- Product sum on opposite endpoints of a middle edge. -/
def outer [DecidableEq V] (G : Finset (V × V)) (y : V × V → ℝ) (g : V × V) : ℝ :=
  (around G y g.1 - y g) * (around G y g.2 - y g)

variable [LinearOrder V]

/-- A vertex and its neighbours. -/
def closed (G : Finset (V × V)) (v : V) : Finset V :=
  insert v ((incident G v).image (fun e => if e.1 = v then e.2 else e.1))

variable [Fintype V]

/-- Candidate vertex pairs when the previously inserted edges are F. -/
def eligible (F : Finset (V × V)) : Finset (V × V) :=
  univ.filter (fun e => e.1 < e.2 ∧ e ∉ F)

/-- Denominator in the transition to the next edge. -/
def available (G S : Finset (V × V)) : ℝ :=
  ∑ e ∈ eligible (G \ S), ways S e

/-- Inadmissible pairs from loops and pairs on inserted edges. -/
def blocked (G S : Finset (V × V)) : ℝ :=
  (∑ v, (degree S v : ℝ) * ((degree S v : ℝ) - 1) / 2) +
    ∑ e ∈ G \ S, ways S e

/-- Probability of completing the target from its remaining edge set S. -/
def finish (G S : Finset (V × V)) : ℝ :=
  orderSum (fun T e => ways T e / available G T) S

/-- Product of unrestricted to restricted denominator ratios, summed over orders. -/
def likelihood (G S : Finset (V × V)) : ℝ :=
  orderSum (fun T _ => pairCount T.card / available G T) S

/-- Remaining points outside a closed vertex neighbourhood. -/
def outside (G S : Finset (V × V)) (v : V) : ℕ :=
  ∑ u ∈ (closed G v)ᶜ, degree S u

/-- Each site meeting a closed neighbourhood of either endpoint of e. -/
def interaction (G : Finset (V × V)) (e : V × V) : Finset (V × V) :=
  (closed G e.1 ∪ closed G e.2).biUnion (incident G)

/-- Whether two vertices coincide or form an already inserted edge. -/
def forbidden (B : Finset (V × V)) (v u : V) : ℝ :=
  (if v = u then 1 else 0) + (if (v,u) ∈ B then 1 else 0) +
    (if (u,v) ∈ B then 1 else 0)

/-- Number of forbidden choices of endpoints on an ordered pair of live sites. -/
def contact (B : Finset (V × V)) (e g : V × V) : ℝ :=
  (forbidden B e.1 g.1 + forbidden B e.1 g.2) +
    (forbidden B e.2 g.1 + forbidden B e.2 g.2)

/-- Initial segments of the rank set, indexed from zero. -/
def ranks (m t : ℕ) : Finset (Fin m) := univ.filter fun i => i.val < t

/-- Forget the proof that each element belongs to the target set. -/
def project {E : Type} (G : Finset E) (S : Finset ↥G) : Finset E :=
  S.map (Function.Embedding.subtype (· ∈ G))

/-- The sites with ranks below t. -/
def residualSet {E : Type} {m : ℕ} {G : Finset E} (π : Fin m ≃ ↥G) (t : ℕ) : Finset E :=
  project G ((ranks m t).map π.toEmbedding)

/-- A statistic determined by the inserted edges in their insertion order. -/
def exterior {E : Type} {m : ℕ} {G : Finset E} (q : ℕ) (W : (Fin m ≃ ↥G) → ℝ) : Prop :=
  ∀ π ρ, (∀ i : Fin m, q ≤ i.val → π i = ρ i) → W π = W ρ

/-- Interaction lists as subsets of the site type. -/
def siteH (G : Finset (V × V)) (i : ↥G) : Finset ↥G :=
  (interaction G i.val).subtype (· ∈ G)

/-- The forbidden count as a function on subsets of the site type. -/
def siteDeficit (G : Finset (V × V)) (S : Finset ↥G) : ℝ := blocked G (project G S)

/-- The number of point pairs blocked by the indicated site when inserted. -/
def siteCharge (G : Finset (V × V)) (S : Finset ↥G) (e : ↥G) : ℝ :=
  ways (project G S) e.val

/-- Deterministic conditions for the prescribed-rank argument. -/
def controlled {A : Type} [Fintype A] (D : ℕ) (H : A → Finset A)
    (Δ : Finset A → ℝ) (charge : Finset A → A → ℝ) : Prop :=
  (∀ e, (H e).card ≤ D) ∧
  (∀ S, 0 ≤ Δ S ∧ Δ S ≤ S.card * (2 * (S.card : ℝ) - 1) ∧
    Δ S ≤ 2 * ∑ e ∈ S, ((H e ∩ S.erase e).card : ℝ) ∧
    (∀ e, 0 ≤ charge S e ∧ charge S e ≤ D) ∧ (∑ e ∈ Sᶜ, charge S e) ≤ Δ S) ∧
  ∀ S T, S.card = T.card → Δ S - Δ T ≤
    4 * ∑ e ∈ S \ T, ((H e ∩ S).card : ℝ) + ∑ e ∈ T \ S, charge S e

/-- Average over all bijections of ranks onto a given set. -/
def orderMean {E : Type} [DecidableEq E] {G : Finset E}
    (f : (Fin G.card ≃ ↥G) → ℝ) : ℝ :=
  (∑ π, f π) / G.card.factorial

/-- The live indicator of an element at time t. -/
def live {E : Type} [DecidableEq E] {G : Finset E} (π : Fin G.card ≃ ↥G) (t : ℕ) (e : E) : ℝ :=
  if e ∈ residualSet π t then 1 else 0

/-- Mean forbidden count at time t for degree d and m edges. -/
def deficitMean (m d t : ℕ) : ℝ :=
  ((d:ℝ)-1) * t * ((t:ℝ)-1) / ((m:ℝ)-1) +
  ((d:ℝ)-1)^2 * t * ((t:ℝ)-1) * (m-t:ℝ) / (((m:ℝ)-1)*((m:ℝ)-2))

/-- Sums for adjacent pairs, outer pairs and triples under a rank order. -/
def pairStat (G : Finset (V × V)) (t : ℕ) (π : Fin G.card ≃ ↥G) : ℝ :=
  adjacent G (residual (residualSet π t) ((t:ℝ)/G.card))

def outerStat (G : Finset (V × V)) (t : ℕ) (π : Fin G.card ≃ ↥G) : ℝ :=
  let y := residual (residualSet π t) ((t:ℝ)/G.card)
  ∑ e ∈ G, outer G y e

def tripleStat (G : Finset (V × V)) (t : ℕ) (π : Fin G.card ≃ ↥G) : ℝ :=
  let y := residual (residualSet π t) ((t:ℝ)/G.card)
  ∑ e ∈ G, y e * outer G y e

/-- Subtract the uniform mean of an order statistic. -/
def fluctuation {E : Type} [DecidableEq E] {G : Finset E}
    (f : (Fin G.card ≃ ↥G) → ℝ) (π : Fin G.card ≃ ↥G) : ℝ := f π - orderMean f

/-- Residual point pairs at the same vertex. -/
def loopCount (S : Finset (V × V)) : ℝ :=
  ∑ v, (degree S v : ℝ) * ((degree S v : ℝ)-1) / 2

/-- Mean loop count at time t. -/
def loopMean (m d t : ℕ) : ℝ :=
  ((d:ℝ)-1) * t * ((t:ℝ)-1) / ((m:ℝ)-1)

/-- Probability that k specified sites outside the first q avoid the next t-q ranks. -/
def survival (m q t k : ℕ) : ℝ :=
  ((m-t).descFactorial k : ℝ) / ((m-q).descFactorial k : ℝ)

/-- Orders with a prescribed terminal set. -/
def fiber {E : Type} [DecidableEq E] (G I : Finset E) : Finset (Fin G.card ≃ ↥G) :=
  univ.filter (fun π => residualSet π I.card = I)

/-- Uniform mean with a prescribed terminal set. -/
def conditioned {E : Type} [DecidableEq E] (G I : Finset E)
    (f : (Fin G.card ≃ ↥G) → ℝ) : ℝ :=
  (∑ π ∈ fiber G I, f π) / (fiber G I).card

/-- Mean forbidden count with a prescribed terminal set I. -/
def forcedMean (G I : Finset (V × V)) (d t : ℕ) : ℝ :=
  let P := survival G.card I.card t
  deficitMean G.card d t + P 3 * (blocked G I - deficitMean G.card d I.card) -
    (2*(d:ℝ)-3) * (P 2-P 3) * (loopCount I - loopMean G.card d I.card)

/-- Product bound from the earlier steps of the order conditional on I. -/
def forcedProduct (G I : Finset (V × V)) (d : ℕ) : ℝ :=
  ∏ t ∈ Ioc I.card G.card, (1 - forcedMean G I d t / pairCount t)⁻¹

/-- Orders with a given terminal set and a prescribed site just before it. -/
def boundary {E : Type} [DecidableEq E] (G I : Finset E) (e : E) :
    Finset (Fin G.card ≃ ↥G) := fiber G I ∩ fiber G (insert e I)

/-- Product beginning with the prescribed boundary step. -/
def boundaryProduct (G J : Finset (V × V)) (d : ℕ) : ℝ :=
  ∏ t ∈ Icc J.card G.card, (1 - forcedMean G J d t / pairCount t)⁻¹

/-- Mean proportion of forbidden pairs at time t. -/
def meanRatio (m d t : ℕ) : ℝ := deficitMean m d t / pairCount t

/-- Singular factor in the likelihood of a q-edge terminal set. -/
def singularProduct (q m : ℕ) : ℝ :=
  ∏ t ∈ Ioc q m, (1 - ((q:ℝ) / t)^2)⁻¹
/-- Other edges incident to a specified endpoint. -/
def sideSites (G : Finset (V × V)) (u : ↥G) (v : V) : Finset ↥G :=
  univ.filter fun i => i.val ∈ (incident G v).erase u.val

/-- Other edges incident to the lower endpoint. -/
def leftSites (G : Finset (V × V)) (u : ↥G) : Finset ↥G := sideSites G u u.val.1

/-- Other edges incident to the higher endpoint. -/
def rightSites (G : Finset (V × V)) (u : ↥G) : Finset ↥G := sideSites G u u.val.2

/-- Neighbours in the line graph. -/
def lineSites (G : Finset (V × V)) (u : ↥G) : Finset ↥G := leftSites G u ∪ rightSites G u
/-- The Liebenau and Wormald asymptotic expression for the count of regular targets. -/
def regularCount (n d m : ℕ) : ℝ :=
  Real.exp (1/4) * ((n-1).choose d : ℝ)^n *
    ((n*(n-1)/2).choose m : ℝ) / ((n*(n-1)).choose (2*m) : ℝ)

/-- Pairing probability with regularCount in place of the exact number of targets. -/
def regularScale (n d m : ℕ) : ℝ := regularCount n d m * (d.factorial : ℝ)^n / pairings m

/-- Sum of log gains evaluated at the mean forbidden proportions. -/
def meanLog (m d : ℕ) : ℝ := ∑ t ∈ Ioc 0 m, -Real.log (1-meanRatio m d t)

/-- Logarithmic likelihood gain at a rank, indexed by remaining edges. -/
def pathLog (G : Finset (V × V)) (π : Fin G.card ≃ ↥G) (t : ℕ) : ℝ :=
  -Real.log (1 - blocked G (residualSet π t) / pairCount t)

/-- Allowed number of stubs outside one closed neighbourhood. -/
def spill (q : ℕ) (L : ℝ) : ℕ := ⌈2*(q:ℝ)*Real.exp (-L)⌉₊

/-- Generating function bound on the total likelihood of almost blocked terminal sets. -/
def terminalCost (n d q : ℕ) (L a z : ℝ) : ℝ :=
  (Nat.factorial (2*q) : ℝ) / 2^q *
    ((n:ℝ) * pairings q * (z / a)^spill q L / z^(2*q) *
      degreeSeries q z ^ (d+1) * degreeSeries q a ^ (n - (d+1)))

/-- Steps before reaching a terminal set, confined to the log cap. -/
def capped (G : Finset (V × V)) (q : ℕ) (L : ℝ) (π : Fin G.card ≃ ↥G) : Prop :=
  ∀ t ∈ Ioc q G.card, pathLog G π t ≤ L

/-- Weight of the steps above the cap index, restricted to the exterior event. -/
def cappedWeight (G : Finset (V × V)) (q : ℕ) (L : ℝ) (π : Fin G.card ≃ ↥G) : ℝ :=
  if capped G q L π then Real.exp (∑ t ∈ Ioc q G.card, pathLog G π t) else 0

/-- All simple graphs on the vertex set with a specified degree sequence. -/
def realizations (j : V → ℕ) : Finset (Finset (V × V)) :=
  univ.filter (fun I => simple I ∧ degree I = j)

/-- Leading log factor for the clique contribution at a fixed terminal size. -/
def cliqueRate (m q : ℕ) : ℝ :=
  q * (3*Real.log q + 4*Real.log 2 - 3 - Real.log m)

/-- Cost from the enumeration scale, ranks through q and the singular product. -/
def cliqueLoss (n d m q : ℕ) : ℝ :=
  let ρ := (d:ℝ)/(n-1:ℝ)
  1 + 4*(q:ℝ)^2/m + 2*q*((d:ℝ)/n) + (d:ℝ)^2/(12*n) +
    200*ρ*(2+Real.log m) + 10*d*ρ^2

/-- Rank-summed coefficient of the edge interaction in the root window. -/
def cliqueTilt (n d q : ℕ) : ℝ :=
  (1+2*((d:ℝ)/n))*(1+Real.log (4*q))/(4*q)

/-- Loss in the bound conditioned on the first exterior edge. -/
def boundaryLoss (n d m q : ℕ) (U : ℝ) : ℝ :=
  cliqueTilt n d q * ((4*q+1)*((d:ℝ)/n)) +
    (80*(q:ℝ)^2 + 4*d*(U+2*q))/m * (1+Real.log m)

/-- Loss for a prescribed terminal set without a prescribed exterior edge. -/
def coarseLoss (m q : ℕ) (W : ℝ) : ℝ :=
  10*Real.sqrt W + 5 + 98*(q:ℝ)^4/(m*W)

/-- Pairing multiplicity and normalization times the conditional likelihood gain. -/
def cliqueValue (n d m q : ℕ) (P : ℝ) : ℝ :=
  regularScale n d m * ((Nat.factorial (2*q):ℝ) * pairings q / (2^q * (m:ℝ)^q)) * P

/-- The vertices in D induce a complete graph in the target. -/
def cliqueOn (G : Finset (V × V)) (D : Finset V) : Prop :=
  ∀ e : V × V, e.1 < e.2 → e.1 ∈ D → e.2 ∈ D → e ∈ G

/-- Only the prescribed vertices may have nonzero degree. -/
def localized (D : Finset V) (j : V → ℕ) : Prop := ∀ v, v ∉ D → j v = 0

/-- Number of edges associated to an even degree sum. -/
def profileSize (j : V → ℕ) : ℕ := (∑ v, j v)/2

/-- Degree moment before normalizing by the number of clique vertices. -/
def moment (j : V → ℕ) (r : ℕ) : ℝ := ∑ v, (j v:ℝ)^r

/-- A uniform lower bound on the number of switch destinations. -/
def margin (j : V → ℕ) : ℝ :=
  let b := univ.sup j
  2*(profileSize j:ℝ)-2*b*(b+1:ℝ)

/-- Conditions on a degree profile used in the root window. -/
def profileOk (m : ℕ) (D : Finset V) (j : V → ℕ) : Prop :=
  let q := profileSize j
  localized D j ∧ ∑ v, j v = 2*q ∧ 1 ≤ q ∧ 2*q ≤ m ∧ q+4 ≤ m ∧ 0 < margin j

/-- Exponent for one profile, including the penalties for simplicity and interaction. -/
def profileRate (n d m : ℕ) (j : V → ℕ) : ℝ :=
  let q := profileSize j
  let U := moment j 2
  let A := U + moment j 3
  cliqueRate m q - cliqueLoss n d m q - boundaryLoss n d m q U -
    A/(2*margin j) - cliqueTilt n d q * (U^2/(2*margin j))

/-- Exponent for a constant residual degree on the clique. -/
def constantRate (n d m q k : ℕ) : ℝ :=
  cliqueRate m q - cliqueLoss n d m q - coarseLoss m q (q*(k:ℝ)^2) -
    ((k:ℝ)+(k:ℝ)^2) - 2*d*Real.log (k.factorial:ℝ)

/-- Moment bounds in the window for residual degrees around θ. -/
def profileEnergy (d : ℕ) (θ z : ℝ) (j : V → ℕ) : ℝ :=
  ((∑ v, (j v:ℝ)) - d*θ)^2 + (moment j 2-d*z)^2 + moment j 3

/-- Logarithmic contribution at the prescribed residual degree and activity. -/
def terminalSlope (c θ z : ℝ) : ℝ :=
  θ/2 * (2*Real.log c + 3*Real.log θ + 2*Real.log 2 - 3 - 2*Real.log z)

/-- Residual degree minimizing the activity bound at multiplier c. -/
def windowMin (c z : ℝ) : ℝ := Real.exp ((2/3)*Real.log (z/(2*c)))

/-- Vertex connectivity at least d, expressed by the absence of a surviving cut.
A Boolean colouring constant along the surviving edges is constant on all survivors. -/
def robust (G : Finset (V × V)) (d : ℕ) : Prop :=
  d < Fintype.card V ∧
    ∀ S : Finset V, S.card < d → ∀ f : V → Bool,
      (∀ e ∈ G, e.1 ∉ S → e.2 ∉ S → f e.1 = f e.2) →
      ∀ u, u ∉ S → ∀ v, v ∉ S → f u = f v

/-- A legal unordered pair of unused points has a unique orientation
from the smaller vertex to the larger. Point labels are local to a vertex. -/
def choices {P : Type} (F : Finset (V × V)) (U : V → Finset P) :
    Finset (Σ _ : V × V, P × P) :=
  (eligible F).sigma fun e => U e.1 ×ˢ U e.2

/-- Remove the selected points from their groups. -/
def consume {P : Type} [DecidableEq P] (U : V → Finset P)
    (a : Σ _ : V × V, P × P) (v : V) : Finset P :=
  if a.1.1 = v then (U v).erase a.2.1
  else if a.1.2 = v then (U v).erase a.2.2 else U v

/-- Uniform selection of legal point pairs until the prescribed number of
draws. Failure contributes zero through the sum over an empty choice set. -/
def draw {P : Type} [DecidableEq P] (G : Finset (V × V)) :
    ℕ → Finset (V × V) → (V → Finset P) → ℝ
  | 0, F, U => if F = G ∧ ∀ v, U v = ∅ then 1 else 0
  | t+1, F, U => ∑ a ∈ choices F U,
      draw G t (insert a.1 F) (consume U a) / (choices F U).card

end EdgeOrders
-- END SHARED DEFINITIONS

open EdgeOrders
open scoped Classical

namespace EdgeOrdersChallenge

theorem tangent (x z : ℝ) (hx : x < 1) (hz : z < 1) :
    -Real.log (1-z) + (x-z)/(1-z) ≤ -Real.log (1-x) := by sorry

theorem logAverage {V : Type} [Fintype V] (r x : V → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1)
    (hx : ∀ i, 0 < x i) (ha : 0 < ∑ i, r i * x i) :
    ∑ i, r i * Real.log (x i) ≤ Real.log (∑ i, r i * x i) := by sorry

theorem expansion (p z x y : ℝ) :
    (1-p-z)*(p+x)*(p+y) =
      (1-p)*p^2 + ((1-p)*p*(x+y)-z*p^2)
        + (1-p)*x*y - p*z*(x+y) - z*x*y := by sorry

theorem absorption (R C L a : ℝ)
    (h : R^2 ≤ C*L + C*L*a*R^2) (ha : C*L*a ≤ 1/2) :
    R^2 ≤ 2*C*L := by sorry

theorem difference {V : Type} [Fintype V] (σ τ : Equiv.Perm V) (w F : V → ℝ)
    (hs : ∀ x, F (σ x) = -F x) (ht : ∀ x, F (τ x) = -F x) :
    ∑ x, F x * mixed σ τ w x = 4 * ∑ x, F x * w x := by sorry

theorem cross (k11 k12 k21 k22 u v w : ℝ) :
    let h := k11 + u + v + w
    let h₁ := k21 + v + w
    let h₂ := k12 + u + w
    let h₃ := k22 + w
    h - h₁ - h₂ + h₃ = k11 - k12 - k21 + k22 := by sorry

theorem constantMatch (n d : ℝ) (hn : 0 < n) (hd : 0 < d) :
    let m := n*d/2
    let a := (d-1)/m
    let W := m*(d-1)
    d^2/(12*n) - a^2*W/24 = (3*d^2-3*d+1)/(12*n*d) := by sorry

theorem success {V : Type} [Fintype V] (p q : V → ℝ) (c : ℝ)
    (hq : mass q univ = 1) (h : ∀ x, c*q x ≤ p x) :
    c ≤ mass p univ := by sorry

theorem restart {V : Type} [Fintype V] (p q : V → ℝ) (c : ℝ)
    (hc : 0 < c) (hq : mass q univ = 1) (hp : mass p univ ≤ 1)
    (hn : ∀ x, 0 ≤ q x) (h : ∀ x, c*q x ≤ p x)
    (A : Finset V) : |mass p A / mass p univ - mass q A| ≤ 1-c := by sorry


variable {V : Type} [LinearOrder V] [Fintype V]

theorem pairPartition (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    available G S + blocked G S = pairCount S.card := by sorry

theorem remainingLower (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    (S.card : ℝ) ≤ available G S := by sorry

theorem finishBounds (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    0 < finish G S ∧ finish G S ≤ 1 := by sorry

theorem cliqueCompletion (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G)
    (hc : saturated G S) : finish G S = 1 := by sorry

theorem terminal (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    likelihood G S * degreeWeight (degree S) =
      (Nat.factorial (2 * S.card) : ℝ) / 2^S.card * finish G S := by sorry

theorem fullOrder (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    finish G G =
      (Nat.factorial d : ℝ) ^ Fintype.card V / pairings G.card *
        (likelihood G G / (Nat.factorial G.card : ℝ)) := by sorry

theorem successfulMass (T : Finset (Finset (V × V))) (d : ℕ)
    (h : ∀ G ∈ T, simple G ∧ regular G d) :
    (∑ G ∈ T, finish G G) ≤ 1 := by sorry

theorem samplerRestart (T : Finset (Finset (V × V))) (d : ℕ) (c : ℝ)
    (ht : T.Nonempty) (hc : 0 < c) (h : ∀ G ∈ T, simple G ∧ regular G d)
    (hl : ∀ G ∈ T, c ≤ (T.card : ℝ) * finish G G)
    (B : Finset (Finset (V × V))) (hb : B ⊆ T) :
    c ≤ ∑ G ∈ T, finish G G ∧
    |(∑ G ∈ B, finish G G) / (∑ G ∈ T, finish G G) - B.card / (T.card : ℝ)| ≤ 1 - c := by sorry

theorem centeredCount (G S : Finset (V × V)) (d : ℕ) (p : ℝ) (hg : simple G)
    (hr : regular G d) (hs : S ⊆ G) (hp : (S.card : ℝ) = (G.card : ℝ) * p) :
    let y := residual S p
    let l := (d : ℝ) - 1
    blocked G S = (G.card : ℝ) * (l*p^2 + (1-p)*l^2*p^2) +
      (1-2*l*p) * adjacent G y + (1-p) * (∑ e ∈ G, outer G y e) -
      ∑ e ∈ G, y e * outer G y e := by sorry

theorem neighborhood (G S : Finset (V × V)) (r : ℕ) (hg : simple G) (hs : S ⊆ G)
    (hne : S.Nonempty) (h : available G S ≤ (S.card : ℝ) * r) :
    ∃ v, outside G S v ≤ r := by sorry

theorem degreeBound (T : Finset (Finset (V × V))) (j : V → ℕ) (q : ℕ)
    (h : ∀ G ∈ T, simple G ∧ G.card = q ∧ degree G = j) :
    (T.card : ℝ) * degreeWeight j ≤ pairings q := by sorry

theorem generating (T : Finset (Finset (V × V))) (q : ℕ) (z : V → ℝ)
    (h : ∀ G ∈ T, simple G ∧ G.card = q) (hz : ∀ v, 0 < z v) :
    (∑ G ∈ T, (∏ v, z v ^ degree G v) / degreeWeight (degree G)) ≤
      pairings q * ∏ v, degreeSeries q (z v) := by sorry

theorem terminalBound (G : Finset (V × V)) (T : Finset (Finset (V × V)))
    (q d r : ℕ) (a z : ℝ) (hg : simple G) (hr : regular G d)
    (hn : 0 < q) (ha : 0 < a) (haz : a ≤ z)
    (h : ∀ S ∈ T, S ⊆ G ∧ S.card = q ∧ available G S ≤ (q : ℝ) * r) :
    (∑ S ∈ T, likelihood G S) ≤
      (Nat.factorial (2*q) : ℝ) / 2^q *
      ((Fintype.card V : ℝ) * pairings q * (z / a)^r / z^(2*q) *
        degreeSeries q z ^ (d+1) * degreeSeries q a ^ (Fintype.card V - (d+1))) := by sorry

omit [Fintype V] in
theorem interactionSize (G : Finset (V × V)) (d : ℕ) (hr : regular G d) (e : V × V) :
    (interaction G e).card ≤ 2*d*(d+1) := by sorry

theorem contactCount (B S : Finset (V × V)) (hs : simple S) :
    (∑ e ∈ S, ∑ f ∈ S, contact B e f) =
    2 * ((∑ v, (degree S v : ℝ) * ((degree S v : ℝ)-1) / 2) + ∑ g ∈ B, ways S g) +
      2 * S.card := by sorry

theorem interactionStar (G S : Finset (V × V)) (hg : simple G) (hs : S ⊆ G) :
    blocked G S ≤ 2 * ∑ e ∈ S, ((interaction G e ∩ S.erase e).card : ℝ) := by sorry

theorem interactionCost (G S T : Finset (V × V)) (hg : simple G) (hs : S ⊆ G)
    (ht : T ⊆ G) (hc : S.card = T.card) :
    blocked G S - blocked G T ≤
      4 * ∑ e ∈ S \ T, ((interaction G e ∩ S).card : ℝ) +
        ∑ e ∈ T \ S, ways S e := by sorry

theorem chargeBudget (G S : Finset (V × V)) (d : ℕ) (hr : regular G d) (hs : S ⊆ G) :
    (∑ e ∈ G \ S, ways S e) ≤ blocked G S ∧ ∀ e, ways S e ≤ (d : ℝ)^2 := by sorry

theorem terminalAverage {E : Type} [DecidableEq E] (G : Finset E) (m q : ℕ) (hq : q ≤ m)
    (w : Finset E → ℝ) (W : (Fin m ≃ ↥G) → ℝ) (he : exterior q W) :
    (q.factorial : ℝ) * (∑ π, W π * ∏ t ∈ Ioc 0 q, w (residualSet π t)) =
      ∑ π, W π * orderSum (fun S _ => w S) (residualSet π q) := by sorry

theorem orderRanks {E : Type} [DecidableEq E] (G : Finset E) (m : ℕ)
    (hm : G.card = m) (w : Finset E → ℝ) :
    orderSum (fun S _ => w S) G =
      ∑ π : Fin m ≃ ↥G, ∏ t ∈ Ioc 0 m, w (residualSet π t) := by sorry

theorem likelihoodOrders (G : Finset (V × V)) (m : ℕ) (hg : simple G) (hm : G.card = m) :
    likelihood G G =
      ∑ π : Fin m ≃ ↥G, Real.exp (∑ t ∈ Ioc 0 m,
        -Real.log (1 - siteDeficit G ((ranks m t).map π.toEmbedding) / pairCount t)) := by sorry

theorem graphModel (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    controlled (2*d*(d+1)) (siteH G) (siteDeficit G) (siteCharge G) := by sorry

theorem livePair {E : Type} [DecidableEq E] (G : Finset E) (t : ℕ) (ht : t ≤ G.card)
    (e f : E) (he : e ∈ G) (hf : f ∈ G) (hne : e ≠ f) :
    orderMean (fun π : Fin G.card ≃ ↥G => live π t e * live π t f) =
      (t:ℝ) * ((t:ℝ)-1) / ((G.card:ℝ)*(G.card-1:ℝ)) := by sorry

theorem liveTriple {E : Type} [DecidableEq E] (G : Finset E) (t : ℕ) (ht : t ≤ G.card)
    (e f g : E) (he : e ∈ G) (hf : f ∈ G) (hg : g ∈ G) (hne : e ≠ f)
    (heg : e ≠ g) (hfg : f ≠ g) :
    orderMean (fun π : Fin G.card ≃ ↥G => live π t e * live π t f * (1-live π t g)) =
      (t:ℝ) * ((t:ℝ)-1) * (G.card-t:ℝ) /
        ((G.card:ℝ)*(G.card-1:ℝ)*(G.card-2:ℝ)) := by sorry

theorem uniformDeficit (G : Finset (V × V)) (d t : ℕ) (hg : simple G) (hr : regular G d)
    (hm : 3 ≤ G.card) (ht : t ≤ G.card) :
    orderMean (fun π : Fin G.card ≃ ↥G => blocked G (residualSet π t)) =
      deficitMean G.card d t := by sorry

theorem centeredDeficit (G : Finset (V × V)) (d t : ℕ) (hg : simple G) (hr : regular G d)
    (hm : 3 ≤ G.card) (ht : t ≤ G.card) (π : Fin G.card ≃ ↥G) :
    blocked G (residualSet π t) - deficitMean G.card d t =
      (1-2*((d:ℝ)-1)*((t:ℝ)/G.card))*fluctuation (pairStat G t) π +
      (1-(t:ℝ)/G.card)*fluctuation (outerStat G t) π - fluctuation (tripleStat G t) π := by sorry

theorem fiberCard {E : Type} [DecidableEq E] (G I : Finset E) (hi : I ⊆ G) :
    (fiber G I).card = I.card.factorial * (G.card-I.card).factorial := by sorry

theorem extendFiber {E : Type} [DecidableEq E] (G I : Finset E) (t : ℕ)
    (hq : I.card ≤ t) (ht : t < G.card) (f : Finset E → ℝ) :
    (G.card-t:ℝ) * conditioned G I (fun π => f (residualSet π (t+1))) =
      conditioned G I (fun π => ∑ e ∈ G \ residualSet π t,
        f (insert e (residualSet π t))) := by sorry

theorem loopStep (G S : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hs : S ⊆ G) :
    (∑ e ∈ G \ S, (loopCount (insert e S) - loopCount S)) =
      2*S.card*((d:ℝ)-1) - 2*loopCount S := by sorry

theorem deficitStep (G S : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hs : S ⊆ G) :
    (∑ e ∈ G \ S, (blocked G (insert e S) - blocked G S)) =
      d*(2*S.card*((d:ℝ)-1) - 2*loopCount S) - 3*(blocked G S - loopCount S) := by sorry

theorem conditionalLoops (G I : Finset (V × V)) (d t : ℕ)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G)
    (hc : I.card+2 ≤ G.card) (hq : I.card ≤ t) (ht : t ≤ G.card) :
    conditioned G I (fun π => loopCount (residualSet π t)) =
      loopMean G.card d t + survival G.card I.card t 2 *
        (loopCount I - loopMean G.card d I.card) := by sorry

theorem conditionalDeficit (G I : Finset (V × V)) (d t : ℕ)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G)
    (hc : I.card+3 ≤ G.card) (hq : I.card ≤ t) (ht : t ≤ G.card) :
    conditioned G I (fun π => blocked G (residualSet π t)) = forcedMean G I d t := by sorry

theorem cliqueLower (G : Finset (V × V)) (d q : ℕ) (hg : simple G) (hr : regular G d)
    (hc : q+3 ≤ G.card) (A : Finset (Finset (V × V)))
    (ha : ∀ I ∈ A, I ⊆ G ∧ I.card = q ∧ saturated G I) :
    (d.factorial : ℝ)^Fintype.card V / pairings G.card *
      ((Nat.factorial (2*q) : ℝ) / (2^q * G.card.descFactorial q)) *
      (∑ I ∈ A, forcedProduct G I d / degreeWeight (degree I)) ≤ finish G G := by sorry

theorem boundaryAverage {E : Type} [DecidableEq E] (G I : Finset E) (e : E)
    (hi : I ⊆ G) (he : e ∈ G \ I) (w : Finset E → ℝ) :
    ((I.card+1).factorial : ℝ) *
      (∑ π ∈ boundary G I e, ∏ t ∈ Ioc 0 G.card, w (residualSet π t)) =
    (∑ π ∈ fiber G (insert e I), ∏ t ∈ Ioc I.card G.card, w (residualSet π t)) *
      orderSum (fun S _ => w S) I := by sorry

theorem maximalLower (G Q : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d)
    (hq : Q ⊆ G) (A : Finset (Finset (V × V)))
    (ha : ∀ I ∈ A, I ⊆ Q ∧ I.card+4 ≤ G.card ∧ saturated G I) :
    (d.factorial : ℝ)^Fintype.card V / pairings G.card *
      (∑ I ∈ A, (Nat.factorial (2*I.card) : ℝ) /
        (2^I.card * G.card.descFactorial (I.card+1) * degreeWeight (degree I)) *
          ∑ e ∈ G \ Q, boundaryProduct G (insert e I) d) ≤ finish G G := by sorry

theorem avoidanceBounds (m q t : ℕ) (hq : q ≤ t) (ht : t ≤ m) (hm : q+3 ≤ m) :
    0 ≤ survival m q t 3 ∧ survival m q t 3 ≤ 1 ∧
    1 - survival m q t 3 ≤ 3 * (t:ℝ) / m ∧
    0 ≤ survival m q t 2 - survival m q t 3 ∧
    survival m q t 2 - survival m q t 3 ≤ (t:ℝ) / m := by sorry

theorem ratioBounds (m d q t : ℕ) (hd : 1 ≤ d) (hm : 4 ≤ m) (hs : d^2 ≤ m)
    (hq : 1 ≤ q) (hqt : q ≤ t) (ht : t ≤ m) :
    0 ≤ meanRatio m d t ∧ meanRatio m d t ≤ ((d:ℝ)-1)*d/(2*(m-1:ℝ)) ∧
    meanRatio m d q - meanRatio m d t ≤ 2 * (t:ℝ) / m := by sorry

theorem prefixEstimate (G I : Finset (V × V)) (d t : ℕ) (hg : simple G)
    (hi : I ⊆ G) (hd : 2 ≤ d) (hs : d^2 ≤ G.card)
    (hq : 1 ≤ I.card) (hc : I.card+3 ≤ G.card) (hqt : I.card ≤ t) (ht : t ≤ G.card) :
    pairCount t - forcedMean G I d t ≤
      (pairCount t - pairCount I.card) * (1 - meanRatio G.card d t) + available G I +
        (5 * pairCount I.card + 2 * d * loopCount I) * (t:ℝ) / G.card := by sorry

theorem boundaryPairs (G I : Finset (V × V)) (e : V × V)
    (hg : simple G) (hi : I ⊆ G) (hc : saturated G I) (he : e ∈ G \ I)
    (hz : ways I e = 0) :
    available G (insert e I) ≤ pairCount (I.card+1) - pairCount I.card +
      ∑ f ∈ I, ways I f := by sorry

theorem singularFactor (q m : ℕ) (h : q ≤ m) :
    singularProduct q m =
      ((2*q).choose q : ℝ) * (m.factorial : ℝ)^2 /
        ((m-q).factorial * ((m+q).factorial : ℝ)) ∧
    singularProduct q m ≤ (4:ℝ)^q := by sorry
omit [Fintype V] in
theorem lineModel (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    ((∀ u, (lineSites G u).card = 2*(d-1)) ∧ (∀ u, u ∉ lineSites G u) ∧
      (∀ u i, i ∈ lineSites G u ↔ u ∈ lineSites G i)) ∧
    ∀ u, (leftSites G u).card = d-1 ∧ (rightSites G u).card = d-1 ∧
      Disjoint (leftSites G u) (rightSites G u) ∧ lineSites G u = leftSites G u ∪ rightSites G u ∧
      ∀ i ∈ leftSites G u, (∑ j ∈ rightSites G u, if j ∈ lineSites G i then (1:ℝ) else 0) ≤ 1 := by sorry

theorem lineDeficit (G : Finset (V × V)) (t : ℕ) (hg : simple G) (π : Fin G.card ≃ ↥G) :
    let X (i : ↥G) := live π t i.val
    (∑ i, X i * ∑ j ∈ lineSites G i, X j) / 2 +
      (∑ u, (1-X u) * (∑ i ∈ leftSites G u, X i) * ∑ j ∈ rightSites G u, X j) =
    blocked G (residualSet π t) := by sorry
theorem gridScale (n d m : ℕ) (hd : 1 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    0 < regularScale n d m ∧
    Real.log (regularScale n d m) =
      1/4 + m * Real.log (1-1/(n:ℝ)) +
        (∑ j ∈ range m, -Real.log (1-(2*(j:ℝ)+1)/(n*(n-1:ℝ)))) -
        n * (∑ i ∈ range d, -Real.log (1-(i:ℝ)/(n-1:ℝ))) := by sorry

theorem gridDeficit (n d m : ℕ) (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m) :
    let ρ := (d:ℝ)/(n-1:ℝ)
    |Real.log (regularScale n d m) + meanLog m d + (d:ℝ)^2/(12*n)| ≤
      200 * ρ * (1 + ∑ t ∈ Ioc 0 m, 1/(t:ℝ)) + 10 * d * ρ^2 := by sorry

theorem matchingScale (n m : ℕ) (hn : 2 ≤ n) (he : n = 2*m) :
    -1/(4*(n-1:ℝ)) ≤ Real.log (regularScale n 1 m) := by sorry

omit [Fintype V] in
theorem siteMatrix (G : Finset (V × V)) :
    (∀ i j, j ∈ siteH G i ↔ i ∈ siteH G j) ∧
    ∀ i j, (univ.filter (fun g => i ∈ leftSites G g ∧ j ∈ rightSites G g)).card ≤
      if j ∈ siteH G i then 4 else 0 := by sorry

theorem subsetAverage {E : Type} [DecidableEq E] (G : Finset E) (t : ℕ) (ht : t ≤ G.card)
    (g : Finset ↥G → ℝ) :
    orderMean (fun π : Fin G.card ≃ ↥G => g ((ranks G.card t).map π.toEmbedding)) =
      (∑ S ∈ powersetCard t univ, g S) / (G.card.choose t : ℝ) := by sorry

theorem independentDeficit (n d m t : ℕ) (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : n*d = 2*m)
    (ht : t ∈ Ioc 0 m) :
    let p := (t:ℝ)/m
    let ℓ := (d:ℝ)-1
    |(m*ℓ*p^2 + m*(1-p)*ℓ^2*p^2)/pairCount t - meanRatio m d t| ≤
      9*((d:ℝ)/(n-1:ℝ))/t := by sorry

theorem innerCharge (G : Finset (V × V)) (hg : simple G)
    (S T I : Finset ↥G) (hi : I ⊆ S) (ht : S \ I ⊆ T) :
    siteDeficit G S - siteDeficit G T ≤ pairCount I.card +
      4 * (∑ e ∈ I, ((siteH G e ∩ T).card : ℝ)) +
        ∑ e ∈ T \ S, siteCharge G S e := by sorry

theorem endContribution (G : Finset (V × V)) (d q : ℕ) (L a z Z : ℝ)
    (hg : simple G) (hr : regular G d) (hq : q ∈ Ioc 0 G.card)
    (ha : 0 < a) (haz : a ≤ z) (hZ : 0 ≤ Z)
    (h : ∀ I : Finset ↥G, I.card = q →
      (∑ π ∈ univ.filter (fun π : Fin G.card ≃ ↥G => (ranks G.card q).map π.toEmbedding = I),
        cappedWeight G q L π) ≤ q.factorial*Z) :
    (∑ π : Fin G.card ≃ ↥G, if L < pathLog G π q ∧ capped G q L π then
      Real.exp (∑ t ∈ Ioc 0 G.card, pathLog G π t) else 0) ≤
      Z * terminalCost (Fintype.card V) d q L a z := by sorry

theorem factorialWindow (q : ℕ) (hq : 0 < q) :
    let A := (q:ℝ)*Real.log q - q + 1
    A ≤ Real.log (q.factorial:ℝ) ∧ Real.log (q.factorial:ℝ) ≤ A + Real.log q := by sorry

theorem terminalLog (n d m q : ℕ) (L a z : ℝ)
    (hd : 1 ≤ d) (he : n*d = 2*m) (hn : d < n) (hq : 0 < q) (ha : 0 < a) (haz : a ≤ z) :
    let θ := 2*(q:ℝ)/d
    let T := terminalCost n d q L a z
    0 < T ∧ Real.log T - q*Real.log m ≤
      q*(Real.log ((d:ℝ)^2/n)+3*Real.log θ-3-2*Real.log z) +
      d*Real.log (degreeSeries q z) +
      (1 + 2*Real.log (2*q) + Real.log n + spill q L*Real.log (z/a) +
        Real.log (degreeSeries q z) + n*Real.log (degreeSeries q a)) := by sorry

theorem weightedCount (j : V → ℕ) (q D : ℕ) (M η : ℝ)
    (hj : ∑ v, j v = 2*q) (hd : ∀ v, j v ≤ D)
    (hm : 0 < M) (hb : M + 2*D*(D+1:ℝ) ≤ 2*q) (hη : 0 ≤ η) :
    let U := ∑ v, (j v:ℝ)^2
    let A := ∑ v, ((j v:ℝ)^2 + (j v:ℝ)^3)
    pairings q / degreeWeight j * Real.exp (-A/(2*M) - η * (U^2/(2*M))) ≤
      ∑ I ∈ realizations j, Real.exp (-η * ∑ e ∈ I, ways I e) := by sorry

theorem cliqueFactor (m q : ℕ) (hq : 1 ≤ q) (hm : 2*q ≤ m) :
    Real.exp (cliqueRate m q - 4*(q:ℝ)^2/m) ≤
      (Nat.factorial (2*q):ℝ) * pairings q / (2^q * (m:ℝ)^q) * singularProduct q m := by sorry

theorem boundaryGain (G I : Finset (V × V)) (e : V × V) (n d m q : ℕ) (U : ℝ)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G) (hs : saturated G I)
    (he : e ∈ G \ I) (hz : ways I e = 0) (hn : Fintype.card V = n) (hm : G.card = m)
    (hd : 2 ≤ d) (hh : 2*d ≤ n) (hq : I.card = q) (hp : 1 ≤ q)
    (ht : 2*q ≤ m) (hc : q+4 ≤ m) (hu : ∑ v, (degree I v:ℝ)^2 ≤ U) :
    Real.exp (cliqueRate m q - cliqueLoss n d m q - boundaryLoss n d m q U -
      cliqueTilt n d q * ∑ e ∈ I, ways I e) ≤
        cliqueValue n d m q (boundaryProduct G (insert e I) d) := by sorry

theorem coarseGain (G I : Finset (V × V)) (n d m q : ℕ) (W : ℝ)
    (hg : simple G) (hr : regular G d) (hi : I ⊆ G) (hs : saturated G I)
    (hn : Fintype.card V = n) (hm : G.card = m)
    (hd : 2 ≤ d) (hh : 2*d ≤ n) (hq : I.card = q) (hp : 1 ≤ q)
    (ht : 2*q ≤ m) (hc : q+3 ≤ m) (hu : d * loopCount I ≤ 2*(q:ℝ)^2)
    (hw : 0 < W) (hw' : ∑ e ∈ I, ways I e ≤ W) :
    Real.exp (cliqueRate m q - cliqueLoss n d m q - coarseLoss m q W) ≤
      cliqueValue n d m q (forcedProduct G I d) := by sorry

theorem maximalProfiles (G : Finset (V × V)) (D : Finset V) (n d m : ℕ)
    (hg : simple G) (hr : regular G d) (hs : cliqueOn G D) (hc : D.card = d)
    (hn : Fintype.card V = n) (hm : G.card = m) (hd : 2 ≤ d) (hh : 2*d ≤ n)
    (J : Finset (V → ℕ)) (hj : ∀ j ∈ J, profileOk m D j) :
    (∑ j ∈ J, Real.exp (profileRate n d m j) / degreeWeight j ^ 2) ≤
      2 * regularCount n d m * finish G G := by sorry

theorem constantProfile (G : Finset (V × V)) (D : Finset V) (n d m q k : ℕ)
    (hg : simple G) (hr : regular G d) (hs : cliqueOn G D) (hc : D.card = d)
    (hn : Fintype.card V = n) (hm : G.card = m) (hd : 2 ≤ d) (hh : 2*d ≤ n)
    (hk : 1 ≤ k) (hk' : 8*k ≤ d) (hq : d*k = 2*q) :
    Real.exp (constantRate n d m q k) ≤ regularCount n d m * finish G G := by sorry

open Filter Topology in
theorem rootProfiles (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ n i*d i = 2*m i)
    (c : ℝ) (hc : 0 < c)
    (hx : Tendsto (fun i => (d i:ℝ)/Real.sqrt (n i)) atTop (𝓝 c))
    (K θ z : ℝ) (hK : 0 < K) (hθ : 0 < θ) (hz : 0 < z) :
    ∃ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ j : Fin (n i) → ℕ,
      Even (∑ v, j v) → profileEnergy (d i) θ z j ≤ K*d i →
      (∀ D, localized D j → profileOk (m i) D j) ∧
      -3*(d i:ℝ)/2 * windowMin ((d i:ℝ)/Real.sqrt (n i)) z -
        z^2/(4*θ^2)*Real.log (d i) - B ≤ profileRate (n i) (d i) (m i) j -
        2*profileSize j*Real.log z ∧
      d i*(terminalSlope c θ z - ε) ≤ profileRate (n i) (d i) (m i) j -
        2*profileSize j*Real.log z := by sorry

open Filter Topology in
theorem growingProfiles (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i)
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop)
    (hx : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∃ q k : ℕ, 1 ≤ k ∧ 8*k ≤ d i ∧ d i*k = 2*q ∧
      (2-ε) * ((d i:ℝ)^3/n i) ≤ constantRate (n i) (d i) (m i) q k := by sorry

open Filter Topology in
theorem denseProfiles (n d m : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hd : ∀ᶠ i in atTop, 1 ≤ d i ∧ 2*d i ≤ n i ∧ n i*d i = 2*m i)
    (hp : Tendsto (fun i => (d i:ℝ)^2/n i) atTop atTop) :
    ∀ᶠ i in atTop, ∃ q k : ℕ, 1 ≤ k ∧ 8*k ≤ d i ∧ d i*k = 2*q ∧
      Real.exp (-64) * ((d i:ℝ)^3/n i) ≤ constantRate (n i) (d i) (m i) q k := by sorry

theorem connectedClique (n d : ℕ) (hd : 2 ≤ d) (hs : 2*d ≤ n) (he : Even (n*d)) :
    ∃ G : Finset (Fin n × Fin n), simple G ∧ regular G d ∧ robust G d ∧
      ∃ D : Finset (Fin n), D.card = d ∧ cliqueOn G D := by sorry

theorem targetDraw {P : Type} [DecidableEq P] (G S : Finset (V × V))
    (hg : simple G) (hs : S ⊆ G) (U : V → Finset P)
    (hu : ∀ v, (U v).card = degree S v) :
    draw G S.card (G \ S) U = finish G S := by sorry

theorem oneRun (G : Finset (V × V)) (d : ℕ) (hg : simple G) (hr : regular G d) :
    draw G (Fintype.card V * d / 2) ∅ (fun _ => (univ : Finset (Fin d))) = finish G G := by sorry

theorem restartBound {W : Type} [Fintype W] (p q : W → ℝ) (c : ℝ)
    (hc : 0 < c) (hq : mass q univ = 1) (hp : mass p univ ≤ 1)
    (hn : ∀ x, 0 ≤ q x) (h : ∀ x, c*q x ≤ p x) :
    c ≤ mass p univ ∧ ∀ B : Finset W, |mass p B / mass p univ - mass q B| ≤ 1-c := by sorry

theorem retryLaw (a s : ℝ) (hs : 0 < s) (hu : s ≤ 1) :
    HasSum (fun k : ℕ => (1-s)^k * a) (a/s) := by sorry

end EdgeOrdersChallenge
