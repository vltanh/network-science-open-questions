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
