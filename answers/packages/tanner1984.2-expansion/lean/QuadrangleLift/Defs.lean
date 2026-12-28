module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace QuadrangleLift

variable {V : Type} [Fintype V]

def neighbors (E : V → V → Prop) (S : Finset V) : Finset V :=
  univ.filter fun y => ∃ x ∈ S, E x y

def Uniform (E : V → V → Prop) (d : ℕ) : Prop :=
  (∀ x, (neighbors E {x}).card = d) ∧ (∀ y, (neighbors (flip E) {y}).card = d)

/-- Expansion strictly greater than a for each nonempty set of size at most T. -/
def Above (E : V → V → Prop) (T a : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → S.card ≤ T → a * S.card < (neighbors E S).card

/-- Incidence certificate at the bipartite Moore bound. Every point can reach
every line by an alternating walk of length three. -/
def Quadrangle (E : V → V → Prop) (q : ℕ) : Prop :=
  Fintype.card V = (q + 1) * (q ^ 2 + 1) ∧ Uniform E (q + 1) ∧
  ∀ x y, ∃ L u, E x L ∧ E u L ∧ E u y

abbrev Label (K : Type) := Option (K × Option (K × Option K))

variable {K : Type} [Field K]

/-- A finite chart of the symplectic quadrangle. -/
def line : Label K → Option K → Label K
  | none, none => none
  | none, some a => some (a, none)
  | some (_, none), none => none
  | some (x, none), some r => some (x, some (r, none))
  | some (a, some (_, none)), none => some (a, none)
  | some (a, some (b, none)), some c => some (a, some (b, some c))
  | some (x, some (_, some r)), none => some (x, some (r, none))
  | some (x, some (y, some r)), some a =>
      some (a, some (x * a - y, some (x * (x * a - y - y) - r)))

def incidence (K : Type) [Field K] (x L : Label K) : Prop := ∃ i, line x i = L

abbrev Port (d h : ℕ) := Fin d × Fin h
abbrev Mix (d h : ℕ) := (Fin d × Fin d) → Equiv.Perm (Fin h)

/-- A lift has a perfect matching between each left and right fiber. -/
def lift {d h : ℕ} (P : Mix d h) (x y : Port d h) : Prop := P (x.1, y.1) x.2 = y.2

def trapped {d h : ℕ} (S T : Finset (Port d h)) : Finset (Mix d h) :=
  univ.filter fun P => neighbors (lift P) S ⊆ T

/-- A finite extremal comparison at the same order and degree, on both sides of F. -/
def Beats {W : Type} [Fintype W] (E : V → V → Prop) (F : W → W → Prop)
    (d T a : ℕ) : Prop :=
  Fintype.card V = Fintype.card W ∧ Uniform E d ∧ Uniform F d ∧
  ¬Above E T a ∧ Above F T a ∧ Above (flip F) T a

end QuadrangleLift
-- END SHARED DEFINITIONS
