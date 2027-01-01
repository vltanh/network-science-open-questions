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

/-!
Free-center Poincaré inequalities for degree-biased exclusion. The graph energy sums both
orientations with factor one half. Configurations are finite subsets of cardinality r.
The clique has vertices of type V, with none as the additional site in its graph realization.
The weighted unit-rate comparison follows by eliminating one vertex at a time.

`oneBody` bounds the shifted walk form below by a scalar quadratic form
with a correction in one direction u. In `tensor` the function on r-sets
is orthogonal to the products of the entries of u. The squared norm after summing
over vacant sites with coefficients u is at most r minus one times its original value.
`slices` sums a walk bound over configurations with one site removed.
The constant K controls the squared norm of the values on occupied sites.

Averaging over each occupied component boundary controls both the error in energy
and the squared norm on the blocked sites. The optimal factor compares the discrete
exclusion gap times the particle count with the walk gap. Its asymptotic formula
holds uniformly in the prescribed minimum degree and the particle count.

The transition operators act by expectation. The gap uses the algebraic ordering of
eigenvalues on the subspace perpendicular to constants in the stationary inner product.
-/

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

open Pendant
open scoped Classical

namespace PendantChallenge

theorem transfer {X Y : Type} (v u : X → ℝ → ℝ) (e : X → ℝ)
    (w z : Y → ℝ → ℝ) (E : Y → ℝ) (s D a : ℝ)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hD : 0 < D)
    (hv : ∀ f c, s * u f c ≤ v f c) (hw : ∀ f c, w f c ≤ D * z f c)
    (h : ∀ b : ℝ, Controls u e b → Controls z E b)
    (hg : Controls v e a) : Controls w E (s*a/D) := by sorry

theorem cliqueIdentity {V : Type} [Fintype V] (g : V → ℝ) (c : ℝ)
    (hc : ∑ i, (g i - c) = 0) :
    (∑ i, ∑ j, (g i - g j)^2) / 2 = (Fintype.card V : ℝ) * ∑ i, (g i - c)^2 := by sorry

theorem fastWalk {V : Type} [Fintype V] (H : Finset V) (t : ℝ)
    (ht : 1 ≤ t) (hm : t^2 ≤ (Fintype.card V : ℝ)) :
    Controls (walkMass H) (walkEnergy H) (t/(t+2)) := by sorry

theorem layers (m k : ℕ) (hk : k < m) :
    (m.choose (k+1):ℝ)*(k+1) = m*((m-1).choose k:ℝ) ∧
    (m.choose k:ℝ)*(m-k) = m*((m-1).choose k:ℝ) := by sorry

theorem massBound {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ)
    (hk : k < Fintype.card V) (c : ℝ) :
    (k:ℝ)*(Fintype.card V - 1)*((Fintype.card V - 1).choose k : ℝ) ≤
      sliceMass H k (indicator V) c := by sorry

theorem cutValue {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ) :
    sliceEnergy H k (indicator V) = H.card*((Fintype.card V - 1).choose k : ℝ) := by sorry

theorem slowExclusion {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ)
    (hk : k < Fintype.card V) (b : ℝ) (hb : 0 ≤ b)
    (hg : Controls (sliceMass H k) (sliceEnergy H k) b) :
    b * k * (Fintype.card V - 1 : ℝ) ≤ H.card := by sorry

theorem obstruction {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ)
    (hk : k < Fintype.card V) (t c : ℝ) (ht : 1 ≤ t)
    (hm : t^2 ≤ (Fintype.card V : ℝ)) (hc : 0 ≤ c)
    (h : ∀ a : ℝ, Controls (walkMass H) (walkEnergy H) a →
      Controls (sliceMass H k) (sliceEnergy H k) (c*a/(k+1))) :
    c*t*k*(Fintype.card V - 1 : ℝ) ≤ H.card*(t+2)*(k+1) := by sorry

theorem noUniversal (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], M ≤ Fintype.card V →
      ∀ (h : V) (k : ℕ), 0 < k → k < Fintype.card V →
        Controls (walkMass {h}) (walkEnergy {h}) (1/3) ∧
        ¬ Controls (sliceMass {h} k) (sliceEnergy {h} k) (c*(1/3)/(k+1)) := by sorry

theorem fiber {V : Type} [Fintype V] (f g : V → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ i, f i ^ 2 = a^2) (hg : ∑ i, g i ^ 2 = b^2) :
    (a-b)^2 ≤ ∑ i, (f i - g i)^2 := by sorry

theorem recenter {V : Type} [Fintype V] (d g : V → ℝ) (n b a c : ℝ)
    (hn : (Fintype.card V : ℝ) = n) (hp : 0 < n) (hb : 0 < b)
    (hd : ∀ i, 0 < d i) (hvol : ∑ i, d i = n*b)
    (ha : ∑ i, g i = n*a) (hc : ∑ i, d i * (g i - c) = 0) :
    n * (∑ i, d i * (g i-a)^2) ≤ b * (∑ i, (d i)⁻¹) * ∑ i, d i * (g i-c)^2 := by sorry

theorem moment {V : Type} [Fintype V] (d g : V → ℝ) (n b s a c t u γ E : ℝ)
    (hn : (Fintype.card V : ℝ) = n) (hp : 0 < n) (hb : 0 < b)
    (hd : ∀ i, 0 < d i) (hvol : ∑ i, d i = n*b)
    (ha : ∑ i, g i = n*a) (hc : ∑ i, d i * (g i - c) = 0)
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hγ : 0 < γ)
    (hr : s * (∑ i, (d i)⁻¹) = n*u^2)
    (hL : s*γ*(∑ i, g i^2) ≤ t^2*E)
    (hP : γ*(∑ i, d i*(g i-c)^2) ≤ E) :
    s*γ*(∑ i, d i*g i^2) ≤ b*(t+u)^2*E := by sorry

theorem attachmentControls {V : Type} [Fintype V] [DecidableEq V] (H : Finset V)
    (hH : H.Nonempty) (k : ℕ) (a : ℝ) :
    (attachment H).Connected ∧
    (Controls (vertexCost (attachment H)) (vertexEnergy (attachment H)) a ↔
      Controls (walkMass H) (walkEnergy H) a) ∧
    (Controls (exclusionCost (attachment H) (k+1)) (exclusionEnergy (attachment H) (k+1)) a ↔
      Controls (sliceMass H k) (sliceEnergy H k) a) := by sorry

theorem graphFailure (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], M ≤ Fintype.card V →
      ∀ (h : V) (r : ℕ), 2 ≤ r → r ≤ Fintype.card V →
        let G := attachment {h}
        G.Connected ∧ Controls (vertexCost G) (vertexEnergy G) (1/3) ∧
          ¬ Controls (exclusionCost G r) (exclusionEnergy G r) (c/(3*r)) := by sorry

theorem occupation {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) :
    vertexEnergy G (tagged r f) ≤ exclusionEnergy G r f ∧
    (∑ i, tagged r f i ^ 2) = r * (∑ A ∈ layer V r, f A ^ 2) ∧
    (∑ i, (G.degree i : ℝ) * tagged r f i ^ 2) = exclusionCost G r f 0 := by sorry

theorem refinedMoment {V : Type} [Fintype V] (d g : V → ℝ) (n b s M a c u γ r E : ℝ)
    (hn : (Fintype.card V : ℝ) = n) (hp : 0 < n) (hb : 0 < b)
    (hd : ∀ i, 0 < d i) (hM : ∀ i, d i ≤ M) (hvol : ∑ i, d i = n*b)
    (ha : ∑ i, g i = n*a) (hc : ∑ i, d i * (g i - c) = 0)
    (hs : 0 < s) (hsM : s ≤ M) (hγ : 0 < γ) (hr : 2 ≤ r)
    (hu : s * (∑ i, (d i)⁻¹) = n*u^2)
    (hL : s*γ*(∑ i, g i^2) ≤ r*E)
    (hP : γ*(∑ i, d i*(g i-c)^2) ≤ E) :
    s*γ*(∑ i, d i*g i^2) ≤
      (s + b * (Real.sqrt (r - s/M) + Real.sqrt (u^2 - s/b))^2)*E := by sorry

theorem meanComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s γ D : ℝ) (hr : 0 < r) (hn : r < Fintype.card V)
    (hs : 0 < s) (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hD : 0 < D) (hm : ∀ A ∈ layer V r, occupiedDegree G A ≤ r*D)
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (max (s*γ/(r*D)) (s*γ/(averageDegree G * (Real.sqrt r + harmonicFactor G s)^2))) := by sorry

theorem refinedComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s M γ : ℝ) (hr : 2 ≤ r) (hn : r < Fintype.card V)
    (hs : 0 < s) (hd : ∀ i, s ≤ (G.degree i : ℝ)) (hM : ∀ i, (G.degree i : ℝ) ≤ M)
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    Controls (exclusionCost G r) (exclusionEnergy G r) (s*γ / refinedDenominator G s M r) := by sorry

theorem regularComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (d γ : ℝ) (hr : 0 < r) (hn : r < Fintype.card V)
    (hd : 0 < d) (hreg : ∀ i, (G.degree i : ℝ) = d) :
    refinedDenominator G d d r = r*d ∧
      (Controls (vertexCost G) (vertexEnergy G) γ ↔
        Controls (exclusionCost G r) (exclusionEnergy G r) (γ / r)) := by sorry

theorem blocked {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (f : Finset V → ℝ) :
    ∃ g : Finset V → V → ℝ, (∀ B i, i ∉ B → g B i = f (insert i B)) ∧
      (∑ B ∈ layer V k, vertexEnergy G (g B)) ≤
      (1 + 6*(k:ℝ)*(2*(k+1)+k*(k+1)^2)) * exclusionEnergy G (k+1) f := by sorry

theorem projection {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (hr : 0 < r) (hn : r < Fintype.card V)
    (hf : ∑ A ∈ layer V r, f A = 0) :
    let F := linearPart r f
    let R := fun A => f A - F A
    let c := siteMean r f
    let b := siteCount V r / projectionScale V r
    (∑ i, c i) = 0 ∧ (∑ A ∈ layer V r, R A) = 0 ∧ (∀ i, siteTotal r R i = 0) ∧
    (∑ A ∈ layer V r, f A ^ 2) = (∑ A ∈ layer V r, F A ^ 2) + ∑ A ∈ layer V r, R A ^ 2 ∧
    (∑ A ∈ layer V r, F A ^ 2) = b * ∑ i, c i ^ 2 ∧
    exclusionEnergy G r f = exclusionEnergy G r F + exclusionEnergy G r R ∧
    exclusionEnergy G r F = b * vertexEnergy G c := by sorry

theorem projectionBound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (H : Finset V) (s e γ a : ℝ)
    (hr : 0 < r) (hn : r < Fintype.card V) (hf : ∑ A ∈ layer V r, f A = 0)
    (ha : ∑ i ∈ H, siteMean r f i = H.card * a) (hs : 0 < s) (he : s ≤ e)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    let θ := H.card * (e-s) / (Fintype.card V * s + H.card * (e-s))
    s*γ*((∑ A ∈ layer V r, f A ^ 2) +
      (r:ℝ)*(layer V r).card / projectionScale V r * θ * a^2) ≤ exclusionEnergy G r f := by sorry

theorem scalar {V : Type} [Fintype V] [DecidableEq V] (r : ℕ)
    (f : Finset V → ℝ) (H : Finset V) (a m : ℝ)
    (hr : 2 ≤ r) (hn : r < Fintype.card V) (hf : ∑ A ∈ layer V r, f A = 0)
    (ha : ∑ i ∈ H, siteMean r f i = H.card * a) :
    let h := (H.card:ℝ) / Fintype.card V
    h * (∑ A ∈ layer V r, ((A ∩ H).card : ℝ) * f A ^ 2) ≤
      ((r:ℝ) - 1) * (∑ A ∈ layer V r, f A ^ 2) +
      r*h^2*(layer V r).card*a^2 + h * ∑ A ∈ (layer V r).filter (· ⊆ H), (f A - m)^2 := by sorry

theorem concentration {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (H : Finset V) (e γ : ℝ)
    (hr : 0 < r) (hm : r < H.card) (he : 0 < e) (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    ∃ z : ℝ, e*γ*(∑ A ∈ (layer V r).filter (· ⊆ H), (f A-z)^2) ≤
      extensionConstant r * exclusionEnergy G r f := by sorry

theorem highMass {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (H : Finset V) (e γ : ℝ) (hm : 0 < H.card)
    (he : 0 < e) (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ)) (hl : ∀ i ∉ H, (G.degree i : ℝ) ≤ e)
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    let m := (H.card:ℝ)
    let n := (Fintype.card V:ℝ)
    exclusionCost G r f 0 ≤ n * (
      m/n * (∑ A ∈ layer V r, ((A ∩ H).card : ℝ) * f A ^ 2) +
      5*r*e/m * (∑ A ∈ layer V r, f A ^ 2) + (2+4*e/m)*exclusionEnergy G r f/(e*γ)) := by sorry

theorem finiteComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (H : Finset V) (s e γ : ℝ) (hr : 2 ≤ r) (hm : r < H.card)
    (hs : 0 < s) (he : s < e) (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hH : ∀ i ∈ H, e ≤ (G.degree i : ℝ)) (hl : ∀ i ∉ H, (G.degree i : ℝ) ≤ e)
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    let n := (Fintype.card V:ℝ)
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (s*γ / (n*finiteLoss r n H.card s e)) := by sorry

theorem quantitative {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s γ : ℝ) (hr : 2 ≤ r) (hn : 16*r < Fintype.card V)
    (hs : 0 < s) (hs' : s ≤ (Fintype.card V:ℝ)/256) (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    let n := (Fintype.card V:ℝ)
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (s*γ / (n*((r:ℝ)-1+(24+80*r+extensionConstant r)*Real.sqrt (s/n)))) := by sorry

theorem uniformComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s γ ρ : ℝ) (hr : 2 ≤ r) (hn : r < Fintype.card V)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (hs : 1 ≤ s) (hs' : s ≤ Fintype.card V * ρ^5)
    (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    Controls (exclusionCost G r) (exclusionEnergy G r)
      (s*γ / (Fintype.card V * ((r:ℝ)-1) * (1+200*ρ))) := by sorry

theorem sharp (n s r : ℕ → ℕ)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hs : Filter.Tendsto (fun i => (s i:ℝ)/n i) Filter.atTop (nhds 0))
    (hb : ∀ i, 1 ≤ s i ∧ s i < n i ∧ 2 ≤ r i ∧ r i < n i) :
    Filter.Tendsto (fun i => bestFactor (n i) (s i) (r i) /
      (((r i:ℝ)/(r i - 1))*((s i:ℝ)/(n i - 1)))) Filter.atTop (nhds 1) := by sorry

theorem octopus {V : Type} [Fintype V] [DecidableEq V] (r : ℕ) (x : V)
    (a : V → ℝ) (f : Finset V → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hx : a x = 0) (hd : 0 < ∑ i, a i) :
    (∑ i, ∑ j, a i * a j * moveEnergy r f i j) ≤
      2 * (∑ i, a i) * (∑ i, a i * moveEnergy r f x i) := by sorry

theorem additiveLift {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (r : ℕ) (g : V → ℝ) (hr : 0 < r) (hn : r < Fintype.card V) (hg : ∑ i, g i = 0) :
    let F := fun A : Finset V => ∑ i ∈ A, g i
    let b := projectionScale V r * siteCount V r
    (∑ A ∈ layer V r, F A) = 0 ∧
    (∑ A ∈ layer V r, F A^2) = b * (∑ i, g i^2) ∧
    weightedExclusion w r F = b * weightedVertex w g := by sorry

theorem reduction {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (x : V) (k : ℕ) (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i) :
    (∀ γ : ℝ, 0 ≤ γ → Controls vertexCounting (weightedVertex w) γ →
      Controls vertexCounting (weightedVertex (reducedRates w x)) γ) ∧
    ∀ f : Finset V → ℝ,
      weightedExclusion (reducedRates w x) (k+1) (fun A => f (includeRemaining x A)) +
      weightedExclusion (reducedRates w x) k (fun A => f (insert x (includeRemaining x A))) ≤
      weightedExclusion w (k+1) f := by sorry

theorem weightedComparison {V : Type} [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (r : ℕ) (hw : ∀ i j, 0 ≤ w i j) (hsym : ∀ i j, w i j = w j i)
    (hr : 0 < r) (hn : r < Fintype.card V) (γ : ℝ) :
    Controls vertexCounting (weightedVertex w) γ ↔
      Controls (exclusionCounting r) (weightedExclusion w r) γ := by sorry

theorem oneBody {V : Type} [Fintype V] (G : SimpleGraph V)
    (s γ τ : ℝ) (hn : 0 < Fintype.card V) (hs : 0 ≤ s)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) (hγ : 0 ≤ γ)
    (hw : Controls (vertexCost G) (vertexEnergy G) γ) (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    let a := (1-τ)*s*γ
    let b := τ*γ*(Fintype.card V - 1 : ℝ)
    ∃ u : V → ℝ, (∑ i, u i^2) = 1 ∧ ∀ g : V → ℝ,
      a*(∑ i, g i^2) - (a+b)*(∑ i, u i*g i)^2 ≤
        vertexEnergy G g - τ*γ*vertexCost G g 0 := by sorry

theorem tensor {V : Type} [Fintype V] [DecidableEq V] (r : ℕ)
    (u : V → ℝ) (f : Finset V → ℝ) (hr : 0 < r) (hu : ∑ i, u i^2 = 1)
    (hc : ∑ A ∈ layer V r, (∏ i ∈ A, u i) * f A = 0) :
    (∑ B ∈ layer V (r-1), (∑ i ∈ Bᶜ, u i * f (insert i B))^2) ≤
      ((r:ℝ)-1) * ∑ A ∈ layer V r, f A^2 := by sorry

theorem slices {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (a b t δ K : ℝ) (u : V → ℝ) (f : Finset V → ℝ) (g : Finset V → V → ℝ)
    (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hδ : 0 < δ)
    (hu : ∑ i, u i^2 = 1)
    (h : ∀ v : V → ℝ, a*(∑ i, v i^2) - (a+b)*(∑ i, u i*v i)^2 ≤
      vertexEnergy G v - t*vertexCost G v 0)
    (hc : ∑ A ∈ layer V r, (∏ i ∈ A, u i) * f A = 0)
    (hg : ∀ B ∈ layer V (r-1), ∀ i ∉ B, g B i = f (insert i B))
    (hK : (∑ B ∈ layer V (r-1), ∑ i ∈ B, (g B i)^2) ≤ K*∑ A ∈ layer V r, f A^2) :
    t*exclusionCost G r f 0 +
      (a-((r:ℝ)-1)*b-(a+b)*(δ*((r:ℝ)-1)+(1+1/δ)*K))*(∑ A ∈ layer V r, f A^2) ≤
      ∑ B ∈ layer V (r-1), vertexEnergy G (g B) := by sorry

theorem averaged {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (f : Finset V → ℝ) (s : ℝ) (hr : 2 ≤ r) (hs : 2*(r:ℝ) ≤ s)
    (hd : ∀ i, s ≤ (G.degree i : ℝ)) :
    ∃ g : Finset V → V → ℝ, (∀ B i, i ∉ B → g B i = f (insert i B)) ∧
      (∑ B ∈ layer V (r-1), ∑ i ∈ B, (g B i)^2) ≤
        (2*((r:ℝ)-1)*r/s) * ∑ A ∈ layer V r, f A^2 ∧
      (∑ B ∈ layer V (r-1), vertexEnergy G (g B)) ≤
        (1+2*(extensionConstant r-1)/s) * exclusionEnergy G r f := by sorry

theorem denseComparison {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (s γ ρ : ℝ) (hr : 2 ≤ r) (hn : r < Fintype.card V)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (hs : 64*(r:ℝ)^4 ≤ s*ρ^2)
    (hd : ∀ i, s ≤ (G.degree i : ℝ))
    (hγ : 0 < γ) (hw : Controls (vertexCost G) (vertexEnergy G) γ) :
    Controls (exclusionCost G r) (exclusionEnergy G r)
      ((1-4*ρ)/(1+ρ) * (s*γ/(s+((r:ℝ)-1)*(Fintype.card V-1:ℝ)))) := by sorry

theorem weightedCut {V : Type} [Fintype V] [DecidableEq V] (H : Finset V) (k : ℕ)
    (hk : k < Fintype.card V) (b : ℝ) (hb : 0 ≤ b)
    (hg : Controls (sliceMass H k) (sliceEnergy H k) b) :
    let m := (Fintype.card V:ℝ)
    b * (H.card + k*(m-1)) * (m-1) ≤ H.card * m := by sorry

theorem sharpBounds (n s r : ℕ) (ρ : ℝ)
    (hb : 1 ≤ s ∧ s < n ∧ 2 ≤ r ∧ r < n)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/16) (hn : 64 ≤ n*ρ^11) :
    let R := bestFactor n s r / ((r:ℝ)*s/(s+((r:ℝ)-1)*(n-1)))
    (1-4*ρ)*(1-1/(n:ℝ))/(1+200*ρ) ≤ R ∧
      R ≤ (1+1/((n:ℝ)-2))^2*(1+2/Real.sqrt ((n:ℝ)-1)) := by sorry

theorem sharpAll (n s r : ℕ → ℕ)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hb : ∀ i, 1 ≤ s i ∧ s i < n i ∧ 2 ≤ r i ∧ r i < n i) :
    Filter.Tendsto (fun i => bestFactor (n i) (s i) (r i) /
      ((r i:ℝ)*s i/(s i+((r i:ℝ)-1)*(n i-1)))) Filter.atTop (nhds 1) := by sorry

theorem chains {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) (hG : G.Connected) (hr : 0 < r) (hn : r < Fintype.card V) :
    reversible univ (fun i => (G.degree i:ℝ)) (walkStep G) ∧
    reversible (layer V r) (occupiedDegree G) (exclusionStep G) ∧
    ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ gaps G r γ δ ∧
      (∀ a : ℝ, Controls (vertexCost G) (vertexEnergy G) a ↔ a ≤ γ) ∧
      (∀ a : ℝ, Controls (exclusionCost G r) (exclusionEnergy G r) a ↔ a ≤ δ) := by sorry

theorem spectralFailure (c : ℝ) (hc : 0 < c) :
    ∃ M : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], M ≤ Fintype.card V →
      ∀ (h : V) (r : ℕ), 2 ≤ r → r ≤ Fintype.card V →
        let G := attachment {h}
        G.Connected ∧ ∃ γ δ : ℝ, 0 < γ ∧ 0 < δ ∧ gaps G r γ δ ∧ r*δ < c*γ := by sorry

theorem spectralFactor (n s r : ℕ) (c : ℝ) (hr : 0 < r) (hn : r < n) :
    validFactor n s r c ↔
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), Fintype.card V = n →
      G.Connected → (∀ i, s ≤ G.degree i) → ∀ γ δ : ℝ, gaps G r γ δ → c*γ ≤ r*δ := by sorry

end PendantChallenge
