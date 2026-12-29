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

end PendantChallenge
