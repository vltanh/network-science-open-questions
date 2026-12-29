module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace HighConnectivity

variable {V : Type}

/-- A symmetric irreflexive relation inducing a regular graph on U. -/
def regular (G : V → V → Prop) (U : Finset V) (d : ℕ) : Prop :=
  (∀ v, ¬G v v) ∧ (∀ v w, G v w → G w v) ∧ ∀ v ∈ U, (U.filter (G v)).card = d

/-- Vertices of U outside S that have a neighbor in S. -/
def boundary (G : V → V → Prop) (U S : Finset V) : Finset V :=
  (U \ S).filter fun w => ∃ v ∈ S, G w v

/-- Count the crossing edges by the endpoints outside S. -/
def cut (G : V → V → Prop) (U S : Finset V) : ℕ :=
  ∑ v ∈ boundary G U S, (S.filter (G v)).card

/-- A strict lower bound on the edge expansion. -/
def expands (G : V → V → Prop) (U : Finset V) (ε : ℝ) : Prop :=
  ∀ S ⊆ U, 0 < S.card → 2*S.card ≤ U.card → ε * S.card < (cut G U S : ℝ)

/-- A path with both ends and all intermediate vertices in the surviving set. -/
def path (G : V → V → Prop) (Y : Finset V) : V → V → Prop :=
  Relation.ReflTransGen fun v w => v ∈ Y ∧ w ∈ Y ∧ G v w

/-- Vertex connectivity at least d on U. -/
def connected (G : V → V → Prop) (U : Finset V) (d : ℕ) : Prop :=
  d < U.card ∧ ∀ X ⊆ U, X.card < d →
    ∀ x ∈ U \ X, ∀ y ∈ U \ X, path G (U \ X) x y

end HighConnectivity
-- END SHARED DEFINITIONS
