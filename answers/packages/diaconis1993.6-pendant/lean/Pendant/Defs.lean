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
