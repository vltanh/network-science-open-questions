module

public import StarGap.IncidenceDefs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StarGap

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

end StarGap
