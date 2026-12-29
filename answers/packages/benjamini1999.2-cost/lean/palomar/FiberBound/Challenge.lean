module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Invariant bond thresholds and finite subgraphs of Cayley graphs

The direct bond formulation uses finite open clusters. The partition formulation
uses finite cells and counts every induced edge in each cell.
-/

@[expose] public section
open Finset MeasureTheory
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace FiberBound

/-- Allowed sizes, child and parent incidences and outgoing counts. -/
def admissible (k m c x f : ℕ) : Prop :=
  (1 ≤ m ∧ m ≤ k ∧ c ≤ m ∧ x ≤ k ∧ f ≤ 1 ∧ (c = m → f = 0)) ∨
  (m = k+1 ∧ c = k ∧ x ≤ k ∧ f ≤ k) ∨
  (m = k+1 ∧ c = 0 ∧ x = 0 ∧ f ≤ k+1)

/-- Contribution of a fiber piece with the charge on tree edges included. -/
def load (k : ℕ) (u : ℝ) (c x f : ℕ) : ℝ :=
  (x:ℝ) * c + u * f - if x = k then u else 0

/-- Amount available to the piece, including its share of the edge budget. -/
def budget (k : ℕ) (u : ℝ) (m : ℕ) : ℝ :=
  if m = k+1 then (k:ℝ)^2 + (k-1:ℝ) * u else (k:ℝ)*m - u

def single (k : ℝ) : ℝ := k^3 / (k^2+1)

def packed (k : ℝ) : ℝ := k*(k+1) - 2*k/(k+1)

end FiberBound

namespace FiberBound

/-- Free product of involutions whose left Cayley tree indexes the fibers. -/
abbrev Base (H : Type) := Monoid.CoprodI (fun _ : H => Multiplicative (ZMod 2))

/-- A tree vertex and the label of a point in its fiber. -/
abbrev Vertex (H : Type) := Base H × H

variable {H : Type}

/-- Crossing the tree edge with label `i`. -/
def step (i : H) : Base H :=
  Monoid.CoprodI.of (i := i) (M := fun _ : H => Multiplicative (ZMod 2))
    (Multiplicative.ofAdd (1 : ZMod 2))

/-- The edge of label i joins the complements of i at the adjacent fibers. -/
def linked (v w : Vertex H) : Prop :=
  ∃ i : H, w.1 = step i * v.1 ∧ v.2 ≠ i ∧ w.2 ≠ i

variable {V : Type}

/-- The number of neighbors of v in K. -/
def induced (R : V → V → Prop) (K : Finset V) (v : V) : ℝ :=
  ((K.filter (R v)).card : ℝ)

/-- Mean degrees of nonempty finite induced subgraphs. -/
def finiteScores (R : V → V → Prop) : Set ℝ :=
  {d | ∃ K : Finset V, K.Nonempty ∧ d = (∑ v ∈ K, induced R K v) / K.card}

/-- Extend a translation of a group to all its labeled fibers. -/
def shift {A : Type} [Group A] (x : A) : Equiv.Perm (A × H) :=
  (Equiv.mulRight x).prodCongr (Equiv.refl H)

/-- A partition into finite cells, indexed by the vertices they contain. -/
def cells (C : V → Finset V) : Prop :=
  (∀ v, v ∈ C v) ∧ ∀ v w, w ∈ C v → C w = C v

variable {G : Type} [Group G]

/-- The action of the Cayley group in the flag coordinates. -/
def move (e : G ≃ V) (g : G) : Equiv.Perm V :=
  (e.symm.trans (Equiv.mulLeft g)).trans e

/-- The given coordinates realize a Cayley graph for the symmetric generating set S. -/
def cayley (R : V → V → Prop) (e : G ≃ V) (S : Finset G) : Prop :=
  1 ∉ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
  (∀ g h : G, R (e g) (e h) ↔ g⁻¹ * h ∈ S)

/-- Root degree under partitions with measurable cells and a measure-preserving
realization of the left translations. The partition opens every internal bond. -/
def lawScores (R : V → V → Prop) (e : G ≃ V) : Set ℝ :=
  {d | ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω)
      (C : Ω → V → Finset V), IsProbabilityMeasure μ ∧
    (∀ ω, cells (C ω)) ∧
    (∀ v, ∀ B : Set (Finset V), MeasurableSet {ω | C ω v ∈ B}) ∧
    (∀ g : G, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
      ∀ ω v, C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    d = ∫ ω, induced R (C ω (e 1)) (e 1) ∂μ}

/-- Degrees and attainable values for the complement ports. -/
def inside (K : Finset (Vertex H)) (v : Vertex H) := induced linked K v

def finiteMeans (H : Type) := finiteScores (linked (H := H))

def invariantMeans (e : G ≃ Vertex H) := lawScores linked e

/-- A Cayley presentation whose left action contains the right translations of the tree. -/
def presentation (e : G ≃ Vertex H) (S : Finset G) : Prop :=
  1 ∉ S ∧ (∀ g ∈ S, g⁻¹ ∈ S) ∧ Subgroup.closure (S : Set G) = ⊤ ∧
  (∀ g h : G, linked (e g) (e h) ↔ g⁻¹ * h ∈ S) ∧
  ∀ x : Base H, ∃ g : G, move e g = shift x

/-- Root means obtainable from a uniform finite family of finite-cell
partitions preserved by the left translations, with repetitions allowed. -/
def periodicMeans (e : G ≃ Vertex H) : Set ℝ :=
  {d | ∃ (Ω : Type) (_f : Fintype Ω) (C : Ω → Vertex H → Finset (Vertex H)),
    Nonempty Ω ∧ (∀ ω, cells (C ω)) ∧
    (∀ g : G, ∃ τ : Equiv.Perm Ω, ∀ ω v,
      C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    d = (∑ ω, inside (C ω (e 1)) (e 1)) / Fintype.card Ω}

end FiberBound

namespace FiberBound

/-- The bags of the incidence tree for q finite factors. -/
abbrev Bags (M Q : Type) [Group M] := Monoid.CoprodI (fun _ : Q => M)

abbrev Flag (M Q : Type) [Group M] := Bags M Q × Equiv.Perm Q

variable {Q : Type}

/-- At a fixed bag, a permutation chooses the image of a set of r labels. -/
def chosen (J : Finset Q) (σ : Equiv.Perm Q) : Finset Q := J.map σ.toEmbedding

/-- Traversing an incident point of label i moves to the bag b·x. -/
def hop {M : Type} [Group M] (i : Q) (b : M) : Bags M Q :=
  Monoid.CoprodI.of (i := i) (M := fun _ : Q => M) b

/-- Two flags in different bags are linked if they select a common point. -/
def joined {M : Type} [Group M] (J : Finset Q) (v w : Flag M Q) : Prop :=
  ∃ i : Q, i ∈ chosen J v.2 ∧ i ∈ chosen J w.2 ∧
    ∃ b : M, b ≠ 1 ∧ w.1 = hop i b * v.1

end FiberBound

namespace FiberBound

open MeasureTheory
variable {V G : Type} [Group G]

/-- Each open bond joins adjacent vertices. Its connected component is finite. -/
def finiteBonds (R B : V → V → Prop) : Prop :=
  (∀ v w, B v w → R v w ∧ B w v) ∧
    ∀ v, {w | Relation.ReflTransGen B v w}.Finite

/-- Root degrees in a space of invariant random open subgraphs with finite clusters.
One can restrict a canonical percolation law to its invariant conull set of such subgraphs. -/
def bondScores (R : V → V → Prop) (e : G ≃ V) (S : Finset G) : Set ℝ :=
  {b | ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (B : Ω → V → V → Prop),
    IsProbabilityMeasure μ ∧ (∀ ω, finiteBonds R (B ω)) ∧
    (∀ v w, MeasurableSet {ω | B ω v w}) ∧
    (∀ g : G, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
      ∀ ω v w, B (τ ω) (move e g v) (move e g w) ↔ B ω v w) ∧
    b = ∫ ω, (∑ s ∈ S, if B ω (e 1) (e s) then (1:ℝ) else 0) ∂μ}

/-- Edge boundary divided by volume for nonempty finite vertex sets. -/
def boundaryRatios (e : G ≃ V) (S : Finset G) : Set ℝ :=
  {c | ∃ K : Finset V, K.Nonempty ∧
    c = (∑ v ∈ K, ∑ s ∈ S, if e (e.symm v*s) ∉ K then (1:ℝ) else 0) / K.card}

end FiberBound
-- END SHARED DEFINITIONS

open FiberBound
open scoped BigOperators

namespace FiberBoundChallenge

/-- Equation (1) `eq:isoperimetry`.
The finite-score supremum and edge-boundary infimum sum to the degree. -/
theorem isoperimetry {G V : Type} [Group G] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (a : ℝ) :
    IsLUB (finiteScores R) a ↔ IsGLB (boundaryRatios e S) (S.card-a) := by sorry

/-- Theorem 1 `thm:degreeFour`.
A Cayley graph of degree four has bond threshold 28/9 and finite-set threshold 16/5. -/
theorem degreeFour :
    ∃ (V G : Type) (_ : Countable V) (_ : Infinite V) (_ : Group G)
      (R : V → V → Prop) (e : G ≃ V) (S : Finset G), cayley R e S ∧ S.card = 4 ∧
      IsGLB (boundaryRatios e S) (4/5) ∧ IsLUB (finiteScores R) (16/5) ∧
      IsLUB (bondScores R e S) (28/9) ∧ 28/9 ∉ bondScores R e S ∧
      28/9 < (S.card:ℝ) - 4/5 := by sorry

/-- Theorem 2 `thm:closedRegion`.
The normalized limit region for invariant open-bond laws with finite clusters. -/
theorem bondRegion (x y : ℝ) :
    (0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x) ↔
    ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ),
      ∃ (V G : Type) (_ : Countable V) (_ : Infinite V) (_ : Group G)
        (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (a b : ℝ),
        cayley R e S ∧ n < S.card ∧ IsGLB (boundaryRatios e S) (S.card-a) ∧
        IsLUB (finiteScores R) a ∧ IsLUB (bondScores R e S) b ∧ a < S.card ∧
        |a/S.card-x| < ε ∧ |b/S.card-y| < ε := by sorry

/-- Theorem 2, partition formulation `thm:closedRegion`.
The equivalent limit region using finite-cell laws. -/
theorem closedRegion (x y : ℝ) :
    (0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x) ↔
    ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ),
      ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
        (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
        IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ a < S.card ∧
        |a/S.card-x| < ε ∧ |b/S.card-y| < ε := by sorry

/-- Theorem 3 `thm:universal`.
Universal comparison, ratio bound and normalized discrepancy bound. -/
theorem universal {G V : Type} [Group G] [Countable V] (R : V → V → Prop) (e : G ≃ V)
    (S : Finset G) (he : cayley R e S) (hs : S.Nonempty) :
    ∃ a b : ℝ, IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧
      0 < a ∧ a ≤ S.card ∧ b ≤ a ∧ S.card * a / (2*S.card-a) ≤ b ∧
      a/2 < b ∧ a-b ≤ (3-2*Real.sqrt 2)*S.card := by sorry

/-- Theorem 4 `thm:strictBound`.
The lower curve and discrepancy bound are strict at each nonamenable graph. -/
theorem strictBound {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (lawScores R e) b)
    (had : a < S.card) :
    S.card * a / (2*S.card-a) + Real.exp (-Real.log (2*S.card) / (1-a/S.card)) / 8 ≤ b ∧
      S.card * a / (2*S.card-a) < b ∧ a-b < (3-2*Real.sqrt 2)*S.card := by sorry

/-- Theorems 3 and 4, bond formulation `thm:strictBound`.
The direct bond threshold, its nonattainment and its finite-degree improvement. -/
theorem bondThreshold {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty) :
    ∃ a b : ℝ, IsGLB (boundaryRatios e S) (S.card-a) ∧ IsLUB (finiteScores R) a ∧
      IsLUB (bondScores R e S) b ∧ b ∉ bondScores R e S ∧ 0 < a ∧ a ≤ S.card ∧
      b ≤ a ∧ S.card*a/(2*S.card-a) ≤ b ∧ a/2 < b ∧
      a-b < (3-2*Real.sqrt 2)*S.card ∧
      (a < S.card → S.card*a/(2*S.card-a) +
        Real.exp (-Real.log (2*S.card)/(1-a/S.card))/8 ≤ b) := by sorry

/-- Corollary 5 `cor:sharpFactor`.
Ratios approach one half along nonamenable Cayley graphs. -/
theorem sharpFactor (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Group G) (R : V → V → Prop) (e : G ≃ V)
      (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧ b < (1/2+ε)*a := by sorry

/-- Corollary 6 `cor:sharpDiscrepancy`.
The normalized discrepancy approaches its universal upper bound. -/
theorem sharpDiscrepancy (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧
      (3-2*Real.sqrt 2-ε)*S.card < a-b := by sorry

/-- Lemma 7 `lem:completion`.
Completing cells and taking finite connected components preserve the supremum. -/
theorem completion {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) :
    lawScores R e ⊆ bondScores R e S ∧
      ∀ b ∈ bondScores R e S, ∃ c ∈ lawScores R e, b ≤ c := by sorry

/-- Equation (2) `eq:transport`.
Inversion interchanges sent and received mass. -/
theorem transport {G : Type} [Group G] (F : G → G → ℝ)
    (hi : ∀ a x y, F (a*x) (a*y) = F x y) :
    ∑' x, F 1 x = ∑' x, F x 1 := by sorry

/-- Proposition 8 `prop:translateBound`.
Minimum-priority translates give an invariant partition from a finite score. -/
theorem translateBound {G V : Type} [Group G] (R : V → V → Prop) (e : G ≃ V)
    (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (t : ℝ) (ht : t ∈ finiteScores R) :
    ∃ b ∈ lawScores R e, S.card * t / (2*S.card-t) ≤ b := by sorry

/-- Proposition 9 `prop:isolatedBound`.
Independent marks reassign isolated vertices and yield a quantitative gain. -/
theorem isolatedBound {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (t : ℝ) (ht : t ∈ finiteScores R) (u : ℝ) (hu : 0 ≤ u) :
    ∃ b ∈ lawScores R e, S.card * t / (2*S.card-t) +
      Real.exp (-u) * (1-S.card*Real.exp (-u*(1-t/S.card))) / 4 ≤ b := by sorry

/-- Proposition 10 `prop:nonattainment`.
Some invariant finite-cluster law strictly improves any given one on an infinite graph. -/
theorem nonattainment {G V : Type} [Group G] [Countable V] [Infinite V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (b : ℝ) (hb : b ∈ bondScores R e S) :
    ∃ c ∈ bondScores R e S, b < c := by sorry

/-- Theorem 11 `thm:strictGap`.
Complement ports give a strict gap and periodic partitions approach the threshold. -/
theorem strictGap (H : Type) [Group H] [Fintype H] (k : ℕ)
    (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Vertex H) (S : Finset G) (a b : ℝ),
      presentation e S ∧ S.card = k^2 ∧
      IsLUB (finiteMeans H) a ∧ IsLUB (invariantMeans e) b ∧ IsLUB (periodicMeans e) b ∧
      b ∉ invariantMeans e ∧ b < a ∧ a < S.card ∧
      a = 2*(k:ℝ)^3/(k^2+1) ∧ b = 2*(k:ℝ)*(1-2/(k+1)^2) := by sorry

/-- Lemma 12 `lem:cayleyModel`.
The complement ports admit a Cayley presentation containing the tree shifts. -/
theorem cayleyModel (H : Type) [Group H] [Fintype H]
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Vertex H) (S : Finset G),
      presentation e S ∧ S.card = k^2 := by sorry

/-- Lemma 13 `lem:piece`.
Local edge charges are bounded by the piece budget and are strict at zero input. -/
theorem piece (k m c x f : ℕ) (u : ℝ) (hk : 2 ≤ k)
    (hu : 0 ≤ u) (hu' : u < 1) (h : admissible k m c x f) :
    load k u c x f ≤ budget k u m ∧ (x = 0 → load k u c x f < budget k u m) := by sorry

/-- Equation (3) `eq:projected`.
Cancel outgoing and incoming charges over the occupied tree. -/
theorem projected {I : Type} (S : Finset I) (k : ℕ) (u : ℝ)
    (m c x f : I → ℕ) (hk : 2 ≤ k) (hu : 0 ≤ u) (hu' : u < 1)
    (ha : ∀ i ∈ S, admissible k (m i) (c i) (x i) (f i))
    (hr : ∃ i ∈ S, x i = 0)
    (hf : ∑ i ∈ S, (f i : ℝ) = ∑ i ∈ S, if x i = k then (1:ℝ) else 0) :
    ∑ i ∈ S, (x i : ℝ) * c i < ∑ i ∈ S, budget k u (m i) := by sorry

/-- Proposition 14 `prop:finiteThreshold`.
Fully branched balls with partial leaf fibers give the finite supremum. -/
theorem finiteThreshold (H : Type) [Fintype H]
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    IsLUB (finiteMeans H) (2 * single k) := by sorry

/-- Equation (4) `eq:singleBudget`.
The single-set budget is bounded by the target rate times the piece size. -/
theorem singleBudget (k m : ℕ) (hk : 2 ≤ k) (hm : m ≤ k+1) :
    budget k ((k:ℝ)^2/(k^2+1)) m ≤ single k * m := by sorry

/-- Equation (5) `eq:singleBall`.
The ball edge counts converge to the claimed density. -/
theorem singleBall (k : ℝ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun n : ℕ => k^2*(k*n+1)/((k^2+1)*n+2*k))
      Filter.atTop (nhds (single k)) := by sorry

/-- Equation (6) `eq:partition`.
Total piece budget for every partition of a fiber. -/
theorem partition {I : Type} (S : Finset I) (k : ℕ) (m : I → ℕ)
    (hk : 2 ≤ k) (hm : ∀ i ∈ S, 0 < m i) (ht : ∑ i ∈ S, m i = k+1) :
    ∑ i ∈ S, budget k ((k:ℝ)/(k+1)) (m i) ≤ packed k := by sorry

/-- Proposition 15 `prop:invariantUpper`.
Averaging the packed budget gives a strict bound on every invariant partition law. -/
theorem invariantUpper {H : Type} [Fintype H] {G : Type} [Group G]
    (e : G ≃ Vertex H) (S : Finset G) (he : presentation e S)
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (d : ℝ) (hd : d ∈ invariantMeans e) :
    d < 2 * packed k / (k+1) := by sorry

/-- Equation (7) `eq:periodicInvariant`.
Periodic means are invariant finite-cell means. -/
theorem periodicInvariant {H : Type} {G : Type} [Group G] (e : G ≃ Vertex H) :
    periodicMeans e ⊆ invariantMeans e := by sorry

/-- Proposition 16 `prop:periodicConstruction`.
Involutions on a finite state space orient and cut the active lines periodically. -/
theorem periodicConstruction {H : Type} [Group H] [Fintype H] {G : Type} [Group G]
    (e : G ≃ Vertex H) (S : Finset G) (he : presentation e S)
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (n : ℕ) (hn : 0 < n) :
    ∃ d ∈ periodicMeans e, 2 * packed k / (k+1) - 4*(k:ℝ)^2/((k+1)^2*n) ≤ d := by sorry

/-- Equation (8) `eq:cuts`.
The degree contribution for a general cut fraction. -/
theorem cuts (k e : ℝ) (hk : 2 ≤ k) :
    2/(k+1) * (2/(k+1)*k^2*(1-e) + (1-2/(k+1))*k*(k+1)) =
      2*packed k/(k+1) - 4*k^2*e/(k+1)^2 := by sorry

/-- Equation (9) `eq:separation`.
The threshold gap and the edge-isoperimetric constant are positive. -/
theorem separation (k : ℝ) (hk : 2 ≤ k) :
    2*single k - 2*packed k/(k+1) =
      2*k*(k-1)^2/((k+1)^2*(k^2+1)) ∧
    2*packed k/(k+1) < 2*single k ∧ 2*single k < k^2 := by sorry

/-- Lemma 17 `lem:selector`.
Selectors on independent uniform flags agree at most at the mean Jaccard rate. -/
theorem selector {Q : Type} [Fintype Q] (J : Finset Q) (hJ : J.Nonempty)
    (f g : Equiv.Perm Q → Q) (hf : ∀ σ, f σ ∈ chosen J σ) (hg : ∀ τ, g τ ∈ chosen J τ) :
    (𝔼 σ, 𝔼 τ, if f σ = g τ then (1:ℝ) else 0) ≤
      𝔼 σ, 𝔼 τ, ((chosen J σ ∩ chosen J τ).card:ℝ) / (chosen J σ ∪ chosen J τ).card := by sorry

/-- Theorem 18 `thm:flagFamily`.
The flag Cayley graph has the stated degree and bounds on both thresholds. -/
theorem flagFamily (M Q : Type) [Group M] [Fintype M] [Fintype Q] (J : Finset Q)
    (m q r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hM : Fintype.card M = m) (hQ : Fintype.card Q = q) (hJ : J.card = r) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Flag M Q) (S : Finset G) (a b d : ℝ),
      cayley (joined J) e S ∧ d = S.card ∧ 0 < d ∧
      d = r * (m-1:ℝ) * (Fintype.card (Equiv.Perm Q) * (r:ℝ) / q) ∧
      IsLUB (finiteScores (joined (M := M) J)) a ∧ IsLUB (lawScores (joined J) e) b ∧
      d / r ≤ a ∧ a ≤ d * ((m+1:ℝ) / (r*(m-1:ℝ))) ∧
      d / (2*r-1:ℝ) ≤ b ∧
      b ≤ d * (1 / (2*r-1:ℝ) + (r-1:ℝ)^2/(r*(2*r-1:ℝ)*(q-1:ℝ)) + 2/(r*(m-1:ℝ))) := by sorry

/-- Equation (12) `eq:additiveExamples`.
The single-label construction approaches discrepancy one sixth of the degree. -/
theorem additiveExamples (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Group G) (R : V → V → Prop) (e : G ≃ V)
      (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧ (1/6-ε)*S.card < a-b := by sorry

/-- Theorem 19 `thm:sharpEnvelope`.
The mixed construction approaches the lower curve at any interior abscissa. -/
theorem sharpEnvelope (x ε : ℝ) (hx : 0 < x) (hx' : x < 1) (hε : 0 < ε) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
      IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ a < S.card ∧
      |a/S.card-x| < ε ∧ |b/S.card-x/(2-x)| < ε := by sorry

/-- Equation (17) `eq:envelopeEstimate`.
Finite parameters give explicit errors at arbitrarily large degrees. -/
theorem envelopeEstimate (r N q : ℕ) (hr : 2 ≤ r) (hn : r < N) (hq : N ≤ q)
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
      IsLUB (finiteScores R) a ∧ IsLUB (bondScores R e S) b ∧
      r / (N:ℝ) ≤ a/S.card ∧
      b/S.card < (r/(N:ℝ))/(2-r/(N:ℝ)) + 3/(r*(r/(N:ℝ))^2) + 3*(r:ℝ)^2/(q-r:ℝ) + δ := by sorry

end FiberBoundChallenge
