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
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Invariant bond thresholds on Cayley graphs

The direct bond formulation uses finite open clusters. The partition formulation
uses finite cells and counts every induced edge in each cell. The programs for
virtually free groups use potentials on masks and balanced tag distributions.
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

/-- Invariant bond laws with a prescribed probability that the root lies
in an infinite open cluster. The score is the expected open degree. -/
def rootScores (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (θ : ℝ) : Set ℝ :=
  {z | ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (B : Ω → V → V → Prop),
    IsProbabilityMeasure μ ∧ (∀ ω v w, B ω v w → R v w ∧ B ω w v) ∧
    (∀ v w, MeasurableSet {ω | B ω v w}) ∧
    (∀ g : G, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
      ∀ ω v w, B (τ ω) (move e g v) (move e g w) ↔ B ω v w) ∧
    θ = μ.real {ω | {v | Relation.ReflTransGen (B ω) (e 1) v}.Infinite} ∧
    z = ∫ ω, (∑ s ∈ S, if B ω (e 1) (e s) then (1:ℝ) else 0) ∂μ}

/-- A nonamenable Cayley graph at exact degree d with finite-set and bond thresholds a and b. -/
def realized (d : ℕ) (a b : ℝ) : Prop :=
  ∃ (V G : Type) (_ : Countable V) (_ : Infinite V) (_ : Group G)
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G),
    cayley R e S ∧ S.card = d ∧ a < d ∧ IsGLB (boundaryRatios e S) (d-a) ∧
    IsLUB (finiteScores R) a ∧ IsLUB (bondScores R e S) b

end FiberBound

namespace FiberBound

namespace Virtual

/-- A free coordinate and an index of the coset. -/
abbrev Site (A H : Type) := FreeGroup A × H

/-- A finite window in the free coordinate containing the identity. -/
abbrev Window (A : Type) := {B : Finset (FreeGroup A) // (1 : FreeGroup A) ∈ B}

abbrev Dir (A : Type) := A × Bool
abbrev Slot {A : Type} (B : Window A) (H : Type) := B.val × H
abbrev Mask {A : Type} (B : Window A) (H : Type) := Slot B H → Bool

/-- Part identifiers and a possible outgoing direction for each identifier. -/
abbrev Tag {A : Type} (B : Window A) (H : Type) :=
  (Slot B H → Slot B H) × (Slot B H → Option (Dir A))

variable {A H G : Type}

def back (d : Dir A) : Dir A := (d.1, !d.2)

def letter (d : Dir A) : FreeGroup A := FreeGroup.mk [d]

/-- The shift subgroup of this Cayley chart contains the free right translations. -/
def treeChart [Group G] (R : Site A H → Site A H → Prop)
    (e : G ≃ Site A H) (S : Finset G) : Prop :=
  cayley R e S ∧ ∀ x : FreeGroup A, ∃ g, move e g = shift x

/-- The window covers the edges at its center and contains paths from the identity
to each of its elements, by right multiplication by letters. -/
def covers (R : Site A H → Site A H → Prop) (B : Window A) : Prop :=
  (∀ h v, R (1,h) v → v.1 ∈ B.val) ∧
  ∀ x ∈ B.val, Relation.ReflTransGen (fun u v : FreeGroup A =>
    v ∈ B.val ∧ ∃ d : Dir A, v = u * letter d) 1 x

/-- Root degrees of uniform finite lists of partitions permuted by translations. -/
def periodic [Group G] (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) : Set ℝ :=
  {b | ∃ (Ω : Type) (_f : Fintype Ω) (C : Ω → Site A H → Finset (Site A H)),
    Nonempty Ω ∧ (∀ ω, cells (C ω)) ∧
    (∀ g : G, ∃ τ : Equiv.Perm Ω, ∀ ω v,
      C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    b = (∑ ω, induced R (C ω (e 1)) (e 1)) / Fintype.card Ω}

variable {B : Window A}

def site (u : Slot B H) : Site A H := (u.1.val, u.2)

def center (B : Window A) (h : H) : Slot B H := (⟨1,B.property⟩, h)

/-- Occurrences of the same vertex in neighboring bags. -/
def overlap (d : Dir A) (u v : Slot B H) : Prop :=
  site u = shift (letter d) (site v)

def agree (d : Dir A) (s t : Mask B H) : Prop :=
  ∀ u v, overlap d u v → s u = t v

/-- Compatible identifiers agree up to a permutation on the overlap.
Exactly one end of each matched pair points across the tree edge. -/
def linkedTags (d : Dir A) (s t : Tag B H) : Prop :=
  ∃ π : Equiv.Perm (Slot B H), ∀ u v, overlap d u v →
    π (s.1 u) = t.1 v ∧ (s.2 (s.1 u) = some d ↔ t.2 (t.1 v) ≠ some (back d))

variable [Fintype H]

def volume (s : Mask B H) : ℕ := #(univ.filter fun h => s (center B h))

def edges (R : Site A H → Site A H → Prop) (s : Mask B H) : ℕ :=
  ∑ h : H, if s (center B h) then #(univ.filter fun u : Slot B H =>
    R (1,h) (site u) ∧ s u) else 0

def reward (R : Site A H → Site A H → Prop) (s : Tag B H) : ℕ :=
  ∑ h : H, #(univ.filter fun u : Slot B H =>
    R (1,h) (site u) ∧ s.1 u = s.1 (center B h))

def score (R : Site A H → Site A H → Prop) (t : ℝ) (s : Mask B H) : ℝ :=
  edges R s - t * volume s

variable [Fintype A]

/-- Feasibility of the potential inequalities at a proposed finite score bound.
An incoming direction at the top of a cone specifies its missing neighbor. -/
def potential (R : Site A H → Site A H → Prop) (B : Window A)
    (t : ℝ) (U : Dir A → Mask B H → ℝ) : Prop :=
  (∀ d, 0 ≤ U d (fun _ => false)) ∧
  (∀ d s (f : Dir A → Mask B H), (∀ i ≠ d, agree i s (f i)) →
    score R t s + ∑ i ∈ univ.erase d, U (back i) (f i) ≤ U d s) ∧
  (∀ s (f : Dir A → Mask B H), (∀ i, agree i s (f i)) →
    score R t s + ∑ i, U (back i) (f i) ≤ 0)

/-- Thresholds certified by the finite linear inequalities on cones. -/
def finiteProgram (R : Site A H → Site A H → Prop) (B : Window A) : Set ℝ :=
  {t | ∃ U, potential R B t U}

/-- One-site probabilities and edge frequencies in the positive directions. -/
def balanced (w : Tag B H → ℝ) (p : A → Tag B H → Tag B H → ℝ) : Prop :=
  (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧
  (∀ a s t, 0 ≤ p a s t) ∧
  (∀ a s t, ¬ linkedTags (a,true) s t → p a s t = 0) ∧
  (∀ a s, ∑ t, p a s t = w s) ∧
  (∀ a t, ∑ s, p a s t = w t)

def value (R : Site A H → Site A H → Prop) (w : Tag B H → ℝ) : ℝ :=
  (∑ s, w s * reward R s) / Fintype.card H

/-- Scores in the finite linear program of oriented bag partitions. -/
def invariantProgram (R : Site A H → Site A H → Prop) (B : Window A) : Set ℝ :=
  {b | ∃ w p, balanced w p ∧ b = value R (B := B) w}

end Virtual

end FiberBound

namespace FiberBound

namespace Virtual

namespace Marginal

open MeasureTheory

/-- Equality of cell labels on a finite list of sites. -/
abbrev Shape (I : Type) := I → I → Bool

variable {A H I V G : Type} {B : Window A}

def pattern (q : I → V) (C : V → Finset V) : Shape I :=
  fun i j => decide (q i ∈ C (q j))

def coded (T : H → I → Slot B H) (s : Tag B H) (h : H) : Shape I :=
  fun i j => decide (s.1 (T h i) = s.1 (T h j))

variable [Group G]

/-- Sites seen from every coset representative, expressed in a single bag. -/
def table (e : G ≃ Site A H) (q : I → G) (T : H → I → Slot B H) : Prop :=
  ∀ h i, site (T h i) = e (e.symm (1,h) * q i)

/-- Distributions on the observed cell pattern for invariant finite-cell laws. -/
def laws (e : G ≃ V) (q : I → G) : Set (Shape I → ℝ) :=
  {d | ∃ (Ω : Type) (_m : MeasurableSpace Ω) (μ : Measure Ω) (C : Ω → V → Finset V),
    IsProbabilityMeasure μ ∧ (∀ ω, cells (C ω)) ∧
    (∀ v, ∀ U : Set (Finset V), MeasurableSet {ω | C ω v ∈ U}) ∧
    (∀ g : G, ∃ τ : Ω ≃ᵐ Ω, MeasurePreserving τ μ μ ∧
      ∀ ω v, C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    ∀ o, d o = ∫ ω, if pattern (e ∘ q) (C ω) = o then 1 else 0 ∂μ}

/-- The same observations under uniform finite lists permuted by translations. -/
def finiteLaws (e : G ≃ V) (q : I → G) : Set (Shape I → ℝ) :=
  {d | ∃ (Ω : Type) (_f : Fintype Ω) (C : Ω → V → Finset V),
    Nonempty Ω ∧ (∀ ω, cells (C ω)) ∧
    (∀ g : G, ∃ τ : Equiv.Perm Ω, ∀ ω v,
      C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    ∀ o, d o = (∑ ω, if pattern (e ∘ q) (C ω) = o then (1:ℝ) else 0) / Fintype.card Ω}

variable [Fintype H]

def weight (T : H → I → Slot B H) (s : Tag B H) (o : Shape I) : ℚ :=
  (#(univ.filter fun h => coded T s h = o) : ℚ) / Fintype.card H

variable [Fintype A]

/-- The rational projection of the one-site marginals after averaging over cosets. -/
def readout (T : H → I → Slot B H) (w : Tag B H → ℝ) (o : Shape I) : ℝ :=
  ∑ s, w s * weight T s o

def program (T : H → I → Slot B H) : Set (Shape I → ℝ) :=
  {d | ∃ w p, balanced w p ∧ d = readout T w}

/-- Expected score for an arbitrary signed rational test of the partition. -/
def payoffs [Fintype I] (c : Shape I → ℚ) (D : Set (Shape I → ℝ)) : Set ℝ :=
  (fun d => ∑ o, (c o:ℝ) * d o) '' D

end Marginal

end Virtual

end FiberBound

namespace FiberBound

namespace Cubic

/-- A decagon over each node of the tree. -/
abbrev Direction := Fin 5
abbrev Seat := Fin 10
abbrev TreeNode := Base Direction
abbrev Corner := TreeNode × Seat

/-- The port with index i consists of the positions 2i and 2i+3 modulo ten. -/
def port (u : Seat) : Direction :=
  ⟨(u.val / 2 + 4 * (u.val % 2)) % 5,Nat.mod_lt _ (by decide)⟩

/-- Edges of the decagon or a matching along a tree edge. -/
def joined (v w : Corner) : Prop :=
  (w.1 = v.1 ∧ (w.2 = v.2+1 ∨ w.2+1 = v.2)) ∨
  w = (step (port v.2) * v.1, v.2)

def cycleCount (M : Finset Seat) := #(M.filter fun u => u+1 ∈ M)

def fullPorts (M : Finset Seat) :=
  univ.filter fun i => #(M.filter fun u => port u = i) = 2

variable {G : Type} [Group G]

def decagonChart (e : G ≃ Corner) (S : Finset G) : Prop :=
  cayley joined e S ∧ ∀ x : TreeNode, ∃ g, move e g = shift x

/-- Root means under a finite uniform list of partitions permuted by translations. -/
def periodicDecagon (e : G ≃ Corner) : Set ℝ :=
  {b | ∃ (Ω : Type) (_f : Fintype Ω) (C : Ω → Corner → Finset Corner),
    Nonempty Ω ∧ (∀ ω, cells (C ω)) ∧
    (∀ g : G, ∃ τ : Equiv.Perm Ω, ∀ ω v,
      C (τ ω) (move e g v) = (C ω v).map (move e g).toEmbedding) ∧
    b = (∑ ω, induced joined (C ω (e 1)) (e 1)) / Fintype.card Ω}

end Cubic

end FiberBound

namespace FiberBound

namespace Axis

/-- Free group on the horizontal generator and the vertical generator. -/
abbrev Words := FreeGroup Bool

abbrev Point := Virtual.Site Bool Unit

def horiz : Words := FreeGroup.of false

def vert (d : Bool) : Words := Virtual.letter (true,d)

def jump (i j : ℕ) (d : Bool) : Words := horiz^j * vert d * (horiz^i)⁻¹

def jumps (A : Finset ℕ) : Finset Words :=
  ((A ×ˢ A) ×ˢ (univ : Finset Bool)).image (fun p => jump p.1.1 p.1.2 p.2)

/-- Coordinates inverted so left group translations act as right tree shifts. -/
def frame : Words ≃ Point where
  toFun x := (x⁻¹,())
  invFun v := v.1⁻¹
  left_inv _ := inv_inv _
  right_inv _ := Prod.ext (inv_inv _) rfl

def adjacent (A : Finset ℕ) (v w : Point) : Prop :=
  w.1 * v.1⁻¹ ∈ jumps A

/-- A packing of translates with start set T on the integer line. -/
def packing (A : Finset ℕ) (T : Set ℤ) : Prop :=
  ∀ x : ℤ, ∀ i ∈ A, ∀ j ∈ A, x-i ∈ T → x-j ∈ T → i = j

def hit (A : Finset ℕ) (T : Set ℤ) (x : ℤ) : Prop := ∃ i ∈ A, x-i ∈ T

def tiles (A : Finset ℕ) : Prop := ∃ T : Set ℤ, packing A T ∧ ∀ x, hit A T x

def repeats (T : Set ℤ) (P : ℕ) : Prop := ∀ x : ℤ, x+P ∈ T ↔ x ∈ T

/-- Fraction of sites covered in the interval from 0 through L−1. -/
def covered (A : Finset ℕ) (T : Set ℤ) (L : ℕ) : ℝ :=
  (#{i ∈ range L | hit A T (i : ℕ)} : ℝ) / L

/-- Disjoint translates of A contained in K, one translate per selected start. -/
def fits (A : Finset ℕ) (K : Finset Point) (Q : Finset Words) : Prop :=
  (∀ x ∈ Q, ∀ i ∈ A, (horiz^i*x,()) ∈ K) ∧
  (∀ x ∈ Q, ∀ y ∈ Q, ∀ i ∈ A, ∀ j ∈ A, horiz^i*x = horiz^j*y → x = y)

end Axis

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

/-- Equation (7) `thm:degreeFour`.
A Cayley graph of degree four has bond threshold 28/9 and finite-set threshold 16/5. -/
theorem degreeFour :
    ∃ (V G : Type) (_ : Countable V) (_ : Infinite V) (_ : Group G)
      (R : V → V → Prop) (e : G ≃ V) (S : Finset G), cayley R e S ∧ S.card = 4 ∧
      IsGLB (boundaryRatios e S) (4/5) ∧ IsLUB (finiteScores R) (16/5) ∧
      IsLUB (bondScores R e S) (28/9) ∧ 28/9 ∉ bondScores R e S ∧
      28/9 < (S.card:ℝ) - 4/5 := by sorry

/-- Theorem F `thm:closedRegion`.
The normalized limit region for invariant open-bond laws with finite clusters. -/
theorem bondRegion (x y : ℝ) :
    (0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x) ↔
    ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ),
      ∃ (V G : Type) (_ : Countable V) (_ : Infinite V) (_ : Group G)
        (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (a b : ℝ),
        cayley R e S ∧ n < S.card ∧ IsGLB (boundaryRatios e S) (S.card-a) ∧
        IsLUB (finiteScores R) a ∧ IsLUB (bondScores R e S) b ∧ a < S.card ∧
        |a/S.card-x| < ε ∧ |b/S.card-y| < ε := by sorry

/-- Theorem F, partition formulation `thm:closedRegion`.
The equivalent limit region using finite-cell laws. -/
theorem closedRegion (x y : ℝ) :
    (0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x) ↔
    ∀ (ε : ℝ), 0 < ε → ∀ (n : ℕ),
      ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
        (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
        IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ a < S.card ∧
        |a/S.card-x| < ε ∧ |b/S.card-y| < ε := by sorry

/-- Theorem B `thm:universal`.
Universal comparison, ratio bound and normalized discrepancy bound. -/
theorem universal {G V : Type} [Group G] [Countable V] (R : V → V → Prop) (e : G ≃ V)
    (S : Finset G) (he : cayley R e S) (hs : S.Nonempty) :
    ∃ a b : ℝ, IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧
      0 < a ∧ a ≤ S.card ∧ b ≤ a ∧ S.card * a / (2*S.card-a) ≤ b ∧
      a/2 < b ∧ a-b ≤ (3-2*Real.sqrt 2)*S.card := by sorry

/-- Theorem C `thm:strictBound`.
The lower curve and discrepancy bound are strict at each nonamenable graph. -/
theorem strictBound {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (lawScores R e) b)
    (had : a < S.card) :
    S.card * a / (2*S.card-a) + Real.exp (-Real.log (2*S.card) / (1-a/S.card)) / 8 ≤ b ∧
      S.card * a / (2*S.card-a) < b ∧ a-b < (3-2*Real.sqrt 2)*S.card := by sorry

/-- Theorem C, bond formulation `thm:strictBound`.
The direct bond threshold, its nonattainment and its finite-degree improvement. -/
theorem bondThreshold {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty) :
    ∃ a b : ℝ, IsGLB (boundaryRatios e S) (S.card-a) ∧ IsLUB (finiteScores R) a ∧
      IsLUB (bondScores R e S) b ∧ b ∉ bondScores R e S ∧ 0 < a ∧ a ≤ S.card ∧
      b ≤ a ∧ S.card*a/(2*S.card-a) ≤ b ∧ a/2 < b ∧
      a-b < (3-2*Real.sqrt 2)*S.card ∧
      (a < S.card → S.card*a/(2*S.card-a) +
        Real.exp (-Real.log (2*S.card)/(1-a/S.card))/8 ≤ b) := by sorry

/-- Corollary 21 `cor:sharpFactor`.
Ratios approach one half along nonamenable Cayley graphs. -/
theorem sharpFactor (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Group G) (R : V → V → Prop) (e : G ≃ V)
      (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧ b < (1/2+ε)*a := by sorry

/-- Corollary 22 `cor:sharpDiscrepancy`.
The normalized discrepancy approaches its universal upper bound. -/
theorem sharpDiscrepancy (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧
      (3-2*Real.sqrt 2-ε)*S.card < a-b := by sorry

/-- Lemma 3 `lem:completion`.
Completing cells and taking finite connected components preserve the supremum. -/
theorem completion {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) :
    lawScores R e ⊆ bondScores R e S ∧
      ∀ b ∈ bondScores R e S, ∃ c ∈ lawScores R e, b ≤ c := by sorry

/-- Equation (11) `eq:transport`.
Inversion interchanges sent and received mass. -/
theorem transport {G : Type} [Group G] (F : G → G → ℝ)
    (hi : ∀ a x y, F (a*x) (a*y) = F x y) :
    ∑' x, F 1 x = ∑' x, F x 1 := by sorry

/-- Proposition 10 `prop:translateBound`.
Minimum-priority translates give an invariant partition from a finite score. -/
theorem translateBound {G V : Type} [Group G] (R : V → V → Prop) (e : G ≃ V)
    (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (t : ℝ) (ht : t ∈ finiteScores R) :
    ∃ b ∈ lawScores R e, S.card * t / (2*S.card-t) ≤ b := by sorry

/-- Proposition 11 `prop:isolatedBound`.
Independent marks reassign isolated vertices and yield a quantitative gain. -/
theorem isolatedBound {G V : Type} [Group G] [Countable V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (t : ℝ) (ht : t ∈ finiteScores R) (u : ℝ) (hu : 0 ≤ u) :
    ∃ b ∈ lawScores R e, S.card * t / (2*S.card-t) +
      Real.exp (-u) * (1-S.card*Real.exp (-u*(1-t/S.card))) / 4 ≤ b := by sorry

/-- Proposition 4 `prop:nonattainment`.
Some invariant finite-cluster law strictly improves any given one on an infinite graph. -/
theorem nonattainment {G V : Type} [Group G] [Countable V] [Infinite V] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (b : ℝ) (hb : b ∈ bondScores R e S) :
    ∃ c ∈ bondScores R e S, b < c := by sorry

/-- Theorem 12 `thm:strictGap`.
Complement ports give a strict gap and periodic partitions approach the threshold. -/
theorem strictGap (H : Type) [Group H] [Fintype H] (k : ℕ)
    (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Vertex H) (S : Finset G) (a b : ℝ),
      presentation e S ∧ S.card = k^2 ∧
      IsLUB (finiteMeans H) a ∧ IsLUB (invariantMeans e) b ∧ IsLUB (periodicMeans e) b ∧
      b ∉ invariantMeans e ∧ b < a ∧ a < S.card ∧
      a = 2*(k:ℝ)^3/(k^2+1) ∧ b = 2*(k:ℝ)*(1-2/(k+1)^2) := by sorry

/-- Lemma 13 `lem:cayleyModel`.
The complement ports admit a Cayley presentation containing the tree shifts. -/
theorem cayleyModel (H : Type) [Group H] [Fintype H]
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Vertex H) (S : Finset G),
      presentation e S ∧ S.card = k^2 := by sorry

/-- Lemma 14 `lem:piece`.
Local edge charges are bounded by the piece budget and are strict at zero input. -/
theorem piece (k m c x f : ℕ) (u : ℝ) (hk : 2 ≤ k)
    (hu : 0 ≤ u) (hu' : u < 1) (h : admissible k m c x f) :
    load k u c x f ≤ budget k u m ∧ (x = 0 → load k u c x f < budget k u m) := by sorry

/-- Equation (14) `eq:projected`.
Cancel outgoing and incoming charges over the occupied tree. -/
theorem projected {I : Type} (S : Finset I) (k : ℕ) (u : ℝ)
    (m c x f : I → ℕ) (hk : 2 ≤ k) (hu : 0 ≤ u) (hu' : u < 1)
    (ha : ∀ i ∈ S, admissible k (m i) (c i) (x i) (f i))
    (hr : ∃ i ∈ S, x i = 0)
    (hf : ∑ i ∈ S, (f i : ℝ) = ∑ i ∈ S, if x i = k then (1:ℝ) else 0) :
    ∑ i ∈ S, (x i : ℝ) * c i < ∑ i ∈ S, budget k u (m i) := by sorry

/-- Proposition 15 `prop:finiteThreshold`.
Fully branched balls with partial leaf fibers give the finite supremum. -/
theorem finiteThreshold (H : Type) [Fintype H]
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1) :
    IsLUB (finiteMeans H) (2 * single k) := by sorry

/-- Equation (15) `eq:singleBudget`.
The single-set budget is bounded by the target rate times the piece size. -/
theorem singleBudget (k m : ℕ) (hk : 2 ≤ k) (hm : m ≤ k+1) :
    budget k ((k:ℝ)^2/(k^2+1)) m ≤ single k * m := by sorry

/-- Equation (16) `eq:singleBall`.
The ball edge counts converge to the claimed density. -/
theorem singleBall (k : ℝ) (hk : 2 ≤ k) :
    Filter.Tendsto (fun n : ℕ => k^2*(k*n+1)/((k^2+1)*n+2*k))
      Filter.atTop (nhds (single k)) := by sorry

/-- Equation (17) `eq:partition`.
Total piece budget for every partition of a fiber. -/
theorem partition {I : Type} (S : Finset I) (k : ℕ) (m : I → ℕ)
    (hk : 2 ≤ k) (hm : ∀ i ∈ S, 0 < m i) (ht : ∑ i ∈ S, m i = k+1) :
    ∑ i ∈ S, budget k ((k:ℝ)/(k+1)) (m i) ≤ packed k := by sorry

/-- Proposition 16 `prop:invariantUpper`.
Averaging the packed budget gives a strict bound on every invariant partition law. -/
theorem invariantUpper {H : Type} [Fintype H] {G : Type} [Group G]
    (e : G ≃ Vertex H) (S : Finset G) (he : presentation e S)
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (d : ℝ) (hd : d ∈ invariantMeans e) :
    d < 2 * packed k / (k+1) := by sorry

/-- Equation (18) `eq:periodicInvariant`.
Periodic means are invariant finite-cell means. -/
theorem periodicInvariant {H : Type} {G : Type} [Group G] (e : G ≃ Vertex H) :
    periodicMeans e ⊆ invariantMeans e := by sorry

/-- Proposition 17 `prop:periodicConstruction`.
Involutions on a finite state space orient and cut the active lines periodically. -/
theorem periodicConstruction {H : Type} [Group H] [Fintype H] {G : Type} [Group G]
    (e : G ≃ Vertex H) (S : Finset G) (he : presentation e S)
    (k : ℕ) (hk : 2 ≤ k) (hH : Fintype.card H = k+1)
    (n : ℕ) (hn : 0 < n) :
    ∃ d ∈ periodicMeans e, 2 * packed k / (k+1) - 4*(k:ℝ)^2/((k+1)^2*n) ≤ d := by sorry

/-- Equation (19) `eq:cuts`.
The degree contribution for a general cut fraction. -/
theorem cuts (k e : ℝ) (hk : 2 ≤ k) :
    2/(k+1) * (2/(k+1)*k^2*(1-e) + (1-2/(k+1))*k*(k+1)) =
      2*packed k/(k+1) - 4*k^2*e/(k+1)^2 := by sorry

/-- Equation (20) `eq:separation`.
The threshold gap and the edge-isoperimetric constant are positive. -/
theorem separation (k : ℝ) (hk : 2 ≤ k) :
    2*single k - 2*packed k/(k+1) =
      2*k*(k-1)^2/((k+1)^2*(k^2+1)) ∧
    2*packed k/(k+1) < 2*single k ∧ 2*single k < k^2 := by sorry

/-- Lemma 18 `lem:selector`.
Selectors on independent uniform flags agree at most at the mean Jaccard rate. -/
theorem selector {Q : Type} [Fintype Q] (J : Finset Q) (hJ : J.Nonempty)
    (f g : Equiv.Perm Q → Q) (hf : ∀ σ, f σ ∈ chosen J σ) (hg : ∀ τ, g τ ∈ chosen J τ) :
    (𝔼 σ, 𝔼 τ, if f σ = g τ then (1:ℝ) else 0) ≤
      𝔼 σ, 𝔼 τ, ((chosen J σ ∩ chosen J τ).card:ℝ) / (chosen J σ ∪ chosen J τ).card := by sorry

/-- Theorem 19 `thm:flagFamily`.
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

/-- Equation (23) `eq:additiveExamples`.
The single-label construction approaches discrepancy one sixth of the degree. -/
theorem additiveExamples (ε : ℝ) (hε : 0 < ε) :
    ∃ (V G : Type) (_ : Group G) (R : V → V → Prop) (e : G ≃ V)
      (S : Finset G) (a b : ℝ), cayley R e S ∧ IsLUB (finiteScores R) a ∧
      IsLUB (lawScores R e) b ∧ 0 < a ∧ a < S.card ∧ (1/6-ε)*S.card < a-b := by sorry

/-- Theorem 20 `thm:sharpEnvelope`.
The mixed construction approaches the lower curve at any interior abscissa. -/
theorem sharpEnvelope (x ε : ℝ) (hx : 0 < x) (hx' : x < 1) (hε : 0 < ε) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
      IsLUB (finiteScores R) a ∧ IsLUB (lawScores R e) b ∧ a < S.card ∧
      |a/S.card-x| < ε ∧ |b/S.card-x/(2-x)| < ε := by sorry

/-- Equation (28) `eq:envelopeEstimate`.
Finite parameters give explicit errors at arbitrarily large degrees. -/
theorem envelopeEstimate (r N q : ℕ) (hr : 2 ≤ r) (hn : r < N) (hq : N ≤ q)
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    ∃ (V G : Type) (_ : Countable V) (_ : Group G) (R : V → V → Prop)
      (e : G ≃ V) (S : Finset G) (a b : ℝ), cayley R e S ∧ n < S.card ∧
      IsLUB (finiteScores R) a ∧ IsLUB (bondScores R e S) b ∧
      r / (N:ℝ) ≤ a/S.card ∧
      b/S.card < (r/(N:ℝ))/(2-r/(N:ℝ)) + 3/(r*(r/(N:ℝ))^2) + 3*(r:ℝ)^2/(q-r:ℝ) + δ := by sorry

open FiberBound.Virtual FiberBound.Virtual.Marginal FiberBound.Cubic

/-- Theorem H `thm:virtuallyFree`.
Given a free subgroup and a transversal, finite programs determine both thresholds. -/
theorem virtuallyFree {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (u : FreeGroup A →* G) (g : H → G)
    (hg : Function.Bijective (fun v : Site A H => u v.1 * g v.2))
    (S : Finset G) (hs : 1 ∉ S) (hi : ∀ x ∈ S, x⁻¹ ∈ S)
    (ht : Subgroup.closure (S : Set G) = ⊤) :
    ∃ (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (B : Window A) (a b : ℚ),
      (∀ x j, e.symm (x,j) = u x⁻¹ * g j) ∧ treeChart R e S ∧ covers R B ∧
      IsLeast (finiteProgram R B) a ∧ IsGreatest (invariantProgram R B) b ∧
      IsGLB (boundaryRatios e S) (S.card-(a:ℝ)) ∧ IsLUB (finiteScores R) a ∧
      IsLUB (periodic R e) b ∧ IsLUB (bondScores R e S) b := by sorry

/-- Theorem I `thm:marginalExact`.
The compact projection of the balanced program equals the closures of both pattern sets. -/
theorem marginalExact {A H I G : Type} [Fintype A] [Fintype H] [Fintype I] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (q : I → G) (B : Window A) (hb : covers R B)
    (T : H → I → Slot B H) (hT : table e q T) :
    IsCompact (program T) ∧ closure (finiteLaws e q) = program T ∧
      closure (laws e q) = program T := by sorry

/-- Corollary 1 `cor:signedOptimum`.
A signed rational test has a rational maximum on the projection and the same supremum for both law classes. -/
theorem signedOptimum {A H I G : Type} [Fintype A] [Fintype H] [Fintype I] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (q : I → G) (B : Window A) (hb : covers R B)
    (T : H → I → Slot B H) (hT : table e q T) (c : Shape I → ℚ) :
    ∃ (b : ℚ) (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ),
      balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)) ∧
      (b:ℝ) = ∑ o, (c o:ℝ) * readout T (fun s => w s) o ∧
      IsGreatest (payoffs c (program T)) b ∧ IsLUB (payoffs c (finiteLaws e q)) b ∧
      IsLUB (payoffs c (laws e q)) b := by sorry

/-- Main theorem `thm:degreeThree`.
The decagon graph is cubic with boundary infimum 6/11 and bond threshold 12/5. -/
theorem degreeThree :
    Countable Corner ∧ Infinite Corner ∧
    ∃ (G : Type) (_ : Group G) (e : G ≃ Corner) (S : Finset G),
      decagonChart e S ∧ S.card = 3 ∧ IsGLB (boundaryRatios e S) (6/11) ∧
      IsLUB (finiteScores joined) (27/11) ∧ IsLUB (bondScores joined e S) (12/5) ∧
      12/5 ∉ bondScores joined e S ∧ 12/5 < (S.card:ℝ) - 6/11 := by sorry

/-- Lemma 23 `lem:windowExists`.
A connected finite window covers the edge table. -/
theorem windowExists {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) : ∃ B : Window A, covers R B := by sorry

/-- Lemma 24 `lem:queryWindow`.
A common window covers all translates of the query by the coset representatives. -/
theorem queryWindow {A H I G : Type} [Fintype A] [Fintype H] [Fintype I] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (q : I → G) :
    ∃ (B : Window A) (T : H → I → Slot B H), covers R B ∧ table e q T := by sorry

/-- Lemma 25 `lem:coneCriterion`.
Feasible potentials characterize the upper bounds on mean degrees of finite sets. -/
theorem coneCriterion {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) (t : ℝ) :
    t ∈ finiteProgram R B ↔ ∀ x ∈ finiteScores R, x ≤ t := by sorry

/-- Proposition 26 `prop:finiteExact`.
A rational minimizing potential certifies the finite threshold and the boundary infimum. -/
theorem finiteExact {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) :
    ∃ (a : ℚ) (U : Dir A → Mask B H → ℚ),
      potential R B a (fun d s => U d s) ∧ IsLeast (finiteProgram R B) a ∧
      IsLUB (finiteScores R) (a:ℝ) ∧ IsGLB (boundaryRatios e S) (S.card-(a:ℝ)) := by sorry

/-- Lemma 27 `lem:tagFrequencies`.
An invariant finite-cell partition supplies balanced one-site and edge frequencies. -/
theorem tagFrequencies {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) :
    lawScores R e ⊆ invariantProgram R B := by sorry

/-- Lemma 28 `lem:phaseCut`.
Rational frequencies give periodic finite-cell partitions with arbitrarily small loss in degree. -/
theorem phaseCut {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B)
    (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ)
    (hp : balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ z ∈ periodic R e, value R (B := B) (fun s => w s) - ε < z := by sorry

/-- Proposition 29 `prop:invariantExact`.
The rational maximum of the tag program equals the periodic, partition and bond suprema. -/
theorem invariantExact {A H G : Type} [Fintype A] [Fintype H] [Group G]
    (R : Site A H → Site A H → Prop) (e : G ≃ Site A H) (S : Finset G)
    (he : treeChart R e S) (B : Window A) (hb : covers R B) :
    ∃ (b : ℚ) (w : Tag B H → ℚ) (p : A → Tag B H → Tag B H → ℚ),
      balanced (fun s => (w s:ℝ)) (fun a s t => (p a s t:ℝ)) ∧
      (b:ℝ) = value R (B := B) (fun s => w s) ∧ IsGreatest (invariantProgram R B) b ∧
      IsLUB (periodic R e) b ∧ IsLUB (lawScores R e) b ∧ IsLUB (bondScores R e S) b := by sorry

/-- Lemma 5 `lem:decagonModel`.
A dihedral permutation action realizes the decagon graph as a cubic Cayley graph. -/
theorem decagonModel :
    ∃ (G : Type) (_ : Group G) (e : G ≃ Corner) (S : Finset G),
      decagonChart e S ∧ S.card = 3 := by sorry

/-- Lemma 6 `lem:portPrice`.
The weight paid to a piece with a full port bounds its internal edges and full ports. -/
theorem portPrice (M : Finset Seat) (h : (fullPorts M).Nonempty) :
    22 * cycleCount M + 2 * #(fullPorts M) + 40 ≤ 27 * M.card := by sorry

/-- Proposition 7 `prop:decagonFinite`.
Tree balls with partial leaf decagons approach the finite upper bound 27/11. -/
theorem decagonFinite : IsLUB (finiteScores joined) (27/11) := by sorry

/-- Proposition 8 `prop:decagonInvariant`.
Packing the fiber costs and cutting periodic lines give the invariant threshold 12/5. -/
theorem decagonInvariant {G : Type} [Group G] (e : G ≃ Corner) (S : Finset G)
    (he : decagonChart e S) :
    IsLUB (periodicDecagon e) (12/5) ∧ IsLUB (lawScores joined e) (12/5) ∧
    IsLUB (bondScores joined e S) (12/5) := by sorry

/-- Proposition 9 `prop:lowDegree`.
Cayley graphs of degree at most two have both suprema equal to their degree. -/
theorem lowDegree {V G : Type} [Countable V] [Group G] (R : V → V → Prop)
    (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hd : S.card ≤ 2) :
    IsLUB (finiteScores R) S.card ∧ IsLUB (bondScores R e S) S.card := by sorry

open FiberBound.Axis

/-- Theorem J `thm:tilingCriterion`.
The invariant supremum reaches the finite bound exactly for integer tiles. -/
theorem tilingCriterion (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) :
    ∃ b : ℚ, IsLUB (bondScores (adjacent A) frame (jumps A)) (b:ℝ) ∧
      IsLUB (Virtual.periodic (adjacent A) frame) (b:ℝ) ∧
      IsLUB (finiteScores (adjacent A)) (2*(A.card:ℝ)) ∧
      (b:ℝ) ≤ 2*A.card ∧ ((b:ℝ) = 2*A.card ↔ tiles A) := by sorry

/-- Corollary 2 `cor:packingBounds`.
The supremum of periodic coverage bounds the gap from both sides. -/
theorem packingBounds (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1)
    (b : ℝ) (hb : IsLUB (bondScores (adjacent A) frame (jumps A)) b) :
    ∃ δ ∈ Set.Icc (0:ℝ) 1,
      IsLUB {ρ : ℝ | ∃ (T : Set ℤ) (P : ℕ), packing A T ∧ 0 < P ∧
        repeats T P ∧ ρ = covered A T P} δ ∧
      2+(2*(A.card:ℝ)-2)*δ ≤ b ∧
      2*(A.card:ℝ)*(1-δ) ≤ (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)-b) ∧
      (δ = 1 ↔ tiles A) := by sorry

/-- Lemma 30 `lem:axisGraph`.
Signed jumps for primitive offsets generate the free group and give degree 2k². -/
theorem axisGraph (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) :
    Virtual.treeChart (adjacent A) frame (jumps A) ∧
    (jumps A).card = 2*A.card^2 := by sorry

/-- Lemma 31 `lem:gateEstimate`.
A dense finite set contains a packing with explicitly bounded uncovered size. -/
theorem gateEstimate (A : Finset ℕ) (h₀ : 0 ∈ A) (K : Finset Point) :
    ∃ Q : Finset Words, fits A K Q ∧
      2*(A.card:ℝ)*(K.card - (A.card:ℝ)*Q.card) ≤
        (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)*K.card - ∑ v ∈ K, induced (adjacent A) K v) := by sorry

/-- Proposition 32 `prop:axisFinite`.
The finite degree supremum is 2k and the boundary infimum is 2k²−2k. -/
theorem axisFinite (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1) :
    IsLUB (finiteScores (adjacent A)) (2*(A.card:ℝ)) ∧
    IsGLB (boundaryRatios frame (jumps A)) (2*(A.card:ℝ)^2-2*A.card) := by sorry

/-- Proposition 33 `prop:packingUpper`.
An interval packing bound controls every invariant finite-cluster law. -/
theorem packingUpper (A : Finset ℕ) (h₀ : 0 ∈ A) (h₁ : A.gcd id = 1)
    (L : ℕ) (hL : 0 < L) (ρ : ℝ) (hr : ∀ T, packing A T → covered A T L ≤ ρ) :
    ∀ b ∈ bondScores (adjacent A) frame (jumps A),
      2*(A.card:ℝ)*(1-ρ) ≤ (2*(A.card:ℝ)-1)*(2*(A.card:ℝ)-b) := by sorry

/-- Proposition 34 `prop:packingLower`.
A periodic packing gives periodic finite cells with an explicit degree guarantee. -/
theorem packingLower (A : Finset ℕ) (h₀ : 0 ∈ A)
    (T : Set ℤ) (hp : packing A T) (P : ℕ) (hP : 0 < P) (ht : repeats T P)
    (n : ℕ) (hn : 0 < n) :
    ∃ b ∈ Virtual.periodic (adjacent A) frame,
      (2+(2*(A.card:ℝ)-2)*covered A T P)*(1-1/(n:ℝ)) ≤ b := by sorry

/-- Lemma 35 `lem:tilePeriod`.
Newman's integer tiling period bound follows by repeating a finite state. -/
theorem tilePeriod (A : Finset ℕ) :
    tiles A ↔ ∃ (T : Set ℤ) (P : ℕ), packing A T ∧ (∀ x, hit A T x) ∧
      0 < P ∧ P ≤ 2^(A.sup id) ∧ repeats T P := by sorry

/-- Corollary 36 `cor:rankTwo`.
The spacing obstruction for the triple gives bounds 5 and 57/10. -/
theorem rankTwo :
    let A : Finset ℕ := {0,1,3}
    cayley (adjacent A) frame (jumps A) ∧ (jumps A).card = 18 ∧ ¬ tiles A ∧
    IsGLB (boundaryRatios frame (jumps A)) 12 ∧ IsLUB (finiteScores (adjacent A)) 6 ∧
    ∃ b : ℚ, IsLUB (bondScores (adjacent A) frame (jumps A)) (b:ℝ) ∧
      5 ≤ (b:ℝ) ∧ (b:ℝ) ≤ 57/10 ∧ (b:ℝ) < 6 := by sorry

/-- Theorem K `thm:rankTwoExact`.
The degree-18 example has unattained invariant threshold 104/19 and finite bound 6. -/
theorem rankTwoExact :
    let A : Finset ℕ := {0,1,3}
    cayley (adjacent A) frame (jumps A) ∧ (jumps A).card = 18 ∧ ¬ tiles A ∧
    IsGLB (boundaryRatios frame (jumps A)) 12 ∧ IsLUB (finiteScores (adjacent A)) 6 ∧
    IsLUB (Virtual.periodic (adjacent A) frame) (104/19) ∧
    IsLUB (bondScores (adjacent A) frame (jumps A)) (104/19) ∧
    104/19 ∉ bondScores (adjacent A) frame (jumps A) := by sorry

/-- Proposition 37 `prop:chargeUpper`.
Balancing the charges on horizontal pieces gives the upper bound 104/19. -/
theorem chargeUpper :
    let A : Finset ℕ := {0,1,3}
    ∀ b ∈ bondScores (adjacent A) frame (jumps A), b ≤ 104/19 := by sorry

/-- Proposition 38 `prop:trackLower`.
The explicit permutation action gives periodic laws approaching 104/19. -/
theorem trackLower (n : ℕ) (hn : 0 < n) :
    let A : Finset ℕ := {0,1,3}
    ∃ b ∈ Virtual.periodic (adjacent A) frame, 104/19*(1-1/(n:ℝ)) ≤ b := by sorry

/-- Equation (3) `thm:infiniteProfile`.
The largest possible expected root degree at prescribed infinite-cluster probability. -/
theorem infiniteProfile {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S)
    (b : ℝ) (hb : IsLUB (bondScores R e S) b) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    IsLUB (rootScores R e S θ) ((1-θ)*b + θ*S.card) ∧
    ((1-θ)*b + θ*S.card ∈ rootScores R e S θ ↔ θ = 1) := by sorry

/-- Equation (2) `thm:zeroProfile`.
The zero-density slice is the finite-cluster problem. -/
theorem zeroProfile {G V : Type} [Group G] [Countable V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) :
    rootScores R e S 0 = bondScores R e S := by sorry

/-- Equation (4) `thm:partialPriority`.
Truncated priority assignments and growth into the unassigned vertices. -/
theorem partialPriority {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (bondScores R e S) b)
    (u : ℝ) (hu : 0 ≤ u) :
    let L := S.card*a/(2*S.card-a)*(1 - Real.exp (-(2-a/S.card)*u)) + 2*Real.exp (-u)
    L ≤ b ∧ (2 < a → L < b) := by sorry

/-- Theorem D `thm:optimizedBound`.
The optimized lower bound and its equality criterion. -/
theorem optimizedBound {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (bondScores R e S) b)
    (had : a < S.card) :
    let β := 1-a/S.card
    let L := S.card*a/(2*S.card-a) + 2*β/(1+β)*Real.exp (-Real.log (a/2) / β)
    2 ≤ b ∧ L ≤ b ∧ (L = b ↔ a = 2) := by sorry

/-- Equation (5) `thm:productThresholds`.
Cartesian product degrees and suprema for the specified factors. -/
theorem productThresholds {G V H W : Type} [Group G] [Group H] [Countable V] [Countable W]
    (R : V → V → Prop) (U : W → W → Prop) (e : G ≃ V) (f : H ≃ W) (S : Finset G) (T : Finset H)
    (he : cayley R e S) (hf : cayley U f T) (a b c d : ℝ)
    (ha : IsLUB (finiteScores R) a) (hb : IsLUB (bondScores R e S) b)
    (hc : IsLUB (finiteScores U) c) (hd : IsLUB (bondScores U f T) d) :
    let P := fun x y : V × W => (R x.1 y.1 ∧ x.2 = y.2) ∨ (x.1 = y.1 ∧ U x.2 y.2)
    let J := (S ×ˢ ({1} : Finset H)) ∪ (({1} : Finset G) ×ˢ T)
    cayley P (e.prodCongr f) J ∧ J.card = S.card + T.card ∧
    IsLUB (finiteScores P) (a+c) ∧ IsLUB (bondScores P (e.prodCongr f) J) (b+d) := by sorry

/-- Theorem E `thm:addThresholds`.
Realizable threshold triples add by Cartesian products. -/
theorem addThresholds (d d' : ℕ) (a b a' b' : ℝ)
    (h : realized d a b) (h' : realized d' a' b') :
    realized (d+d') (a+a') (b+b') := by sorry

/-- Theorem G `thm:uniformRegion`.
At every sufficiently large exact degree the whole region is approximated uniformly. -/
theorem uniformRegion (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d → ∀ x y : ℝ,
      0 ≤ x → x ≤ 1 → x/(2-x) ≤ y → y ≤ x →
      ∃ a b : ℝ, realized d a b ∧ |a/d-x| < ε ∧ |b/d-y| < ε := by sorry

/-- Equation (8) `thm:exactDegreeRegion`.
Limit region at all prescribed sufficiently large degrees. -/
theorem exactDegreeRegion (x y : ℝ) :
    (0 ≤ x ∧ x ≤ 1 ∧ x/(2-x) ≤ y ∧ y ≤ x) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ d : ℕ, N ≤ d →
      ∃ a b : ℝ, realized d a b ∧ |a/d-x| < ε ∧ |b/d-y| < ε := by sorry

/-- Equation (6) `thm:everyDegreeGap`.
A uniform positive gap is possible at every degree starting at three. -/
theorem everyDegreeGap (d : ℕ) (hd : 3 ≤ d) :
    realized d ((d:ℝ)-6/11) ((d:ℝ)-3/5) := by sorry

/-- Theorem A `thm:rootInterval`.
All possible mean degrees at a prescribed infinite-cluster probability. -/
theorem rootInterval {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S)
    (b : ℝ) (hb : IsLUB (bondScores R e S) b) (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (z : ℝ) :
    z ∈ rootScores R e S θ ↔
      2*θ ≤ z ∧ (z < (1-θ)*b + θ*S.card ∨ θ = 1 ∧ z = S.card) := by sorry

/-- Equation (13) `thm:bonusBound`.
The improvement from packing translates of an arbitrary finite witness. -/
theorem bonusBound {G V : Type} [Group G] [Countable V] [Infinite V]
    (R : V → V → Prop) (e : G ≃ V) (S : Finset G) (he : cayley R e S) (hs : S.Nonempty)
    (a b : ℝ) (ha : IsLUB (finiteScores R) a) (hb : IsLUB (bondScores R e S) b)
    (F : Finset V) (hF : F.Nonempty) (u : ℝ) (hu : 0 ≤ u) :
    let r := (∑ v ∈ F, induced R F v) / F.card
    let C := F.biUnion fun v =>
      F.map (e.symm.trans ((Equiv.inv G).trans (Equiv.mulLeft (e.symm v)))).toEmbedding
    S.card*a/(2*S.card-a)*(1 - Real.exp (-(2-a/S.card)*u)) + 2*Real.exp (-u) +
      max 0 (r-2)*(F.card*(Real.exp (-u*F.card)*(1/C.card))) ≤ b := by sorry

end FiberBoundChallenge
