module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Pendant

/-- Poincaré inequality with a free center and unnormalized measures. -/
def Controls {X : Type} (mass : X → ℝ → ℝ) (energy : X → ℝ) (a : ℝ) :=
  ∀ f, ∃ c : ℝ, a * mass f c ≤ energy f

variable {V : Type} [Fintype V]
abbrev VertexData (V : Type) := ℝ × (V → ℝ)
def walkMass (H : Finset V) (f : VertexData V) (c : ℝ) :=
  (H.card:ℝ) * (f.1 - c)^2 + (∑ i ∈ H, (f.2 i - c)^2) + (Fintype.card V - 1 : ℝ) * ∑ i, (f.2 i - c)^2
def walkEnergy (H : Finset V) (f : VertexData V) :=
  (∑ i ∈ H, (f.1 - f.2 i)^2) + (∑ i, ∑ j, (f.2 i - f.2 j)^2) / 2
abbrev SliceData (V : Type) := (Finset V → ℝ) × (Finset V → ℝ)
def layer (V : Type) [Fintype V] (r : ℕ) := (univ : Finset V).powersetCard r

variable [DecidableEq V]
def layerMass (H : Finset V) (r : ℕ) (d : ℝ) (f : Finset V → ℝ) (c : ℝ) :=
  ∑ A ∈ layer V r, (d + (A ∩ H).card) * (f A - c)^2
def sliceMass (H : Finset V) (k : ℕ) (f : SliceData V) (c : ℝ) :=
  let b := (Fintype.card V - 1 : ℝ)
  layerMass H (k+1) ((k+1 : ℝ)*b) f.1 c + layerMass H k (H.card+k*b) f.2 c
def internal (r : ℕ) (f : Finset V → ℝ) :=
  (∑ A ∈ layer V r, ∑ x ∈ A, ∑ y ∈ Aᶜ, (f A - f (insert y (A.erase x)))^2) / 2
def exits (h : V) (k : ℕ) := ((univ : Finset V).erase h).powersetCard k
def sliceEnergy (H : Finset V) (k : ℕ) (f : SliceData V) :=
  internal (k+1) f.1 + internal k f.2 +
    ∑ h ∈ H, ∑ A ∈ exits h k, (f.2 A - f.1 (insert h A))^2
def indicator (V : Type) : SliceData V := (fun _ => 0, fun _ => 1)

/-- Weighted and counting costs for the graph walk. -/
def vertexCost (G : SimpleGraph V) (g : V → ℝ) (c : ℝ) :=
  ∑ i, (G.degree i : ℝ) * (g i - c)^2
def vertexCounting (g : V → ℝ) (c : ℝ) := ∑ i, (g i - c)^2
def vertexEnergy (G : SimpleGraph V) (g : V → ℝ) :=
  (∑ i, ∑ j, if G.Adj i j then (g i - g j)^2 else 0) / 2

/-- Occupied degree counts proposals even when the destination is blocked. -/
def occupiedDegree (G : SimpleGraph V) (A : Finset V) : ℝ := ∑ i ∈ A, (G.degree i : ℝ)
def exclusionCost (G : SimpleGraph V) (r : ℕ) (f : Finset V → ℝ) (c : ℝ) :=
  ∑ A ∈ layer V r, occupiedDegree G A * (f A - c)^2
def exclusionCounting (r : ℕ) (f : Finset V → ℝ) (c : ℝ) :=
  ∑ A ∈ layer V r, (f A - c)^2

/-- Changes along the oriented edge from i to j. -/
def moveEnergy (r : ℕ) (f : Finset V → ℝ) (i j : V) :=
  ∑ A ∈ (layer V r).filter (fun A => i ∈ A ∧ j ∉ A), (f A - f (insert j (A.erase i)))^2
def exclusionEnergy (G : SimpleGraph V) (r : ℕ) (f : Finset V → ℝ) :=
  (∑ i, ∑ j, if G.Adj i j then moveEnergy r f i j else 0) / 2

/-- Euclidean lengths on the occupation fibers. -/
def tagged (r : ℕ) (f : Finset V → ℝ) (i : V) :=
  Real.sqrt (∑ A ∈ (layer V r).filter (fun A => i ∈ A), f A ^ 2)
def averageDegree (G : SimpleGraph V) : ℝ :=
  (∑ i, (G.degree i : ℝ)) / Fintype.card V
def harmonicFactor (G : SimpleGraph V) (s : ℝ) :=
  Real.sqrt (s * (∑ i, (G.degree i : ℝ)⁻¹) / Fintype.card V)

/-- Subtract the contribution from constant degree in the reciprocal-degree term. -/
def spread (G : SimpleGraph V) (s : ℝ) :=
  Real.sqrt ((harmonicFactor G s)^2 - s / averageDegree G)
def refinedDenominator (G : SimpleGraph V) (s M : ℝ) (r : ℕ) :=
  s + averageDegree G * (Real.sqrt ((r : ℝ) - s / M) + spread G s)^2

/-- The unit-rate gap identity of Caputo, Liggett and Richthammer (4.1). -/
def CaputoLiggettRichthammer (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∀ a : ℝ, Controls vertexCounting (vertexEnergy G) a ↔
    Controls (exclusionCounting r) (exclusionEnergy G r) a

/-- The extra vertex is none. Its neighbors are the images of H under some. -/
def attachment (H : Finset V) : SimpleGraph (Option V) :=
  SimpleGraph.fromRel fun i j => match i, j with
    | none, some v => v ∈ H
    | some _, some _ => True
    | _, _ => False
def splitSites (g : Option V → ℝ) : VertexData V := (g none, fun v => g (some v))
def splitLayers (f : Finset (Option V) → ℝ) : SliceData V :=
  (fun A => f (A.map Function.Embedding.some), fun A => f A.insertNone)
def siteTotal (r : ℕ) (f : Finset V → ℝ) (i : V) :=
  ∑ A ∈ (layer V r).filter (fun A => i ∈ A), f A
def siteCount (V : Type) [Fintype V] (r : ℕ) : ℝ :=
  ((Fintype.card V - 1).choose (r - 1) : ℝ)
def siteMean (r : ℕ) (f : Finset V → ℝ) (i : V) := siteTotal r f i / siteCount V r
def projectionScale (V : Type) [Fintype V] (r : ℕ) : ℝ :=
  ((Fintype.card V : ℝ) - r) / (Fintype.card V - 1 : ℝ)
def linearPart (r : ℕ) (f : Finset V → ℝ) (A : Finset V) :=
  (∑ i ∈ A, siteMean r f i) / projectionScale V r
def extensionConstant (r : ℕ) :=
  1 + 6*((r:ℝ)-1)*(2*r+((r:ℝ)-1)*r^2)
def finiteLoss (r : ℕ) (n m s e : ℝ) :=
  max ((r:ℝ)-1) ((n*s+m*(e-s))/(m*(e-s))) + 5*r*e/m + (2+4*e/m+extensionConstant r)*s/e

/-- The admissible comparison factors on n sites with minimum degree at least s. -/
def validFactor (n s r : ℕ) (c : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), Fintype.card W = n →
    G.Connected → (∀ i, s ≤ G.degree i) → ∀ γ : ℝ, 0 < γ →
    Controls (vertexCost G) (vertexEnergy G) γ →
    Controls (exclusionCost G r) (exclusionEnergy G r) (c*γ/r)
def bestFactor (n s r : ℕ) : ℝ := sSup {c : ℝ | validFactor n s r c}

/-- Dirichlet sums with symmetric nonnegative jump rates. -/
def rateEnergy (w F : V → V → ℝ) : ℝ := (∑ i, ∑ j, w i j * F i j) / 2
def weightedVertex (w : V → V → ℝ) (g : V → ℝ) :=
  rateEnergy w (fun i j => (g i - g j)^2)
def weightedExclusion (w : V → V → ℝ) (r : ℕ) (f : Finset V → ℝ) :=
  rateEnergy w (moveEnergy r f)
def remaining (x : V) := univ.erase x
def includeRemaining (x : V) (A : Finset (remaining x)) : Finset V :=
  A.map (Function.Embedding.subtype (· ∈ remaining x))
def reducedRates (w : V → V → ℝ) (x : V) (i j : remaining x) : ℝ :=
  w i j + w x i * w x j / (∑ u : remaining x, w x u)

/-- The vertex transition averages over neighbors. -/
def walkStep (G : SimpleGraph V) (g : V → ℝ) (i : V) :=
  (∑ j, if G.Adj i j then g j else 0) / (G.degree i:ℝ)

/-- Each proposal chooses a directed edge with occupied source, uniformly over
such edges. An occupied destination leaves the configuration unchanged. -/
def exclusionStep (G : SimpleGraph V) (f : Finset V → ℝ) (A : Finset V) :=
  (∑ i ∈ A, ∑ j, if G.Adj i j then
    f (if j ∈ A then A else insert j (A.erase i)) else 0) / occupiedDegree G A

def reversible {X : Type} (S : Finset X) (w : X → ℝ) (P : (X → ℝ) → X → ℝ) : Prop :=
  (∀ x ∈ S, 0 < w x ∧ P (fun _ => 1) x = 1) ∧
  (∀ f, (∀ y ∈ S, 0 ≤ f y) → ∀ x ∈ S, 0 ≤ P f x) ∧
  ∀ f g, ∑ x ∈ S, w x*g x*P f x = ∑ x ∈ S, w x*f x*P g x

/-- The largest eigenvalue on the subspace perpendicular to constants. -/
def second {X : Type} (S : Finset X) (w : X → ℝ) (P : (X → ℝ) → X → ℝ)
    (β : ℝ) : Prop :=
  IsGreatest {b : ℝ | ∃ f : X → ℝ,
    (∑ x ∈ S, w x*f x) = 0 ∧ (∑ x ∈ S, w x*f x^2) = 1 ∧
    ∀ x ∈ S, P f x = b*f x} β

def gaps (G : SimpleGraph V) (r : ℕ) (γ δ : ℝ) : Prop :=
  second univ (fun i => (G.degree i:ℝ)) (walkStep G) (1-γ) ∧
  second (layer V r) (occupiedDegree G) (exclusionStep G) (1-δ)

end Pendant
-- END SHARED DEFINITIONS
