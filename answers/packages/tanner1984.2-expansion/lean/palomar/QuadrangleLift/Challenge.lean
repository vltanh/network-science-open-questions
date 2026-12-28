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

/-!
# Uniform expansion and generalized quadrangles

Compare a coordinate quadrangle with a lift of a complete bipartite
graph of the same order and degree. A union bound on the lift certifies
strictly better minimum expansion at the prescribed cap.
-/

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

open QuadrangleLift

namespace QuadrangleLiftChallenge

theorem chart (K : Type) [Field K] [Fintype K] :
    Quadrangle (incidence K) (Fintype.card K) := by sorry

theorem grid (K : Type) [Field K] [Fintype K] :
    ∃ S : Finset (Label K), S.card = 2 * (Fintype.card K + 1) ∧
      (neighbors (incidence K) S).card ≤ (Fintype.card K + 1) ^ 2 := by sorry

theorem permutation (h : ℕ) (hh : 0 < h) (A B : Finset (Fin h)) :
    (((univ : Finset (Equiv.Perm (Fin h))).filter fun p => ∀ x ∈ A, p x ∈ B).card : ℝ) ≤
      (Fintype.card (Equiv.Perm (Fin h)) : ℝ) * ((B.card : ℝ) / h) ^ A.card := by sorry

theorem rectangle (d h : ℕ) (hd : 0 < d) (hh : 0 < h) (S Y : Finset (Port d h)) :
    ((trapped S Y).card : ℝ) ≤ (Fintype.card (Mix d h) : ℝ) *
      ((Y.card : ℝ) / (d * h)) ^ (d * S.card) := by sorry

theorem term (n d a b t T : ℕ) (hn : 0 < n) (hab : d = a + b) (ht : t ≤ T)
    (hc : 4 * n * 3 ^ a * (a * T) ^ b ≤ n ^ b) :
    (n.choose t : ℝ) * n.choose (a * t) * (((a * t : ℕ) : ℝ) / n) ^ (d * t) ≤
      (1 / 4 : ℝ) ^ t := by sorry

theorem existence (d h a b T : ℕ) (hd : 0 < d) (hh : 0 < h)
    (hab : d = a + b) (hT : a * T ≤ d * h)
    (hc : 4 * (d * h) * 3 ^ a * (a * T) ^ b ≤ (d * h) ^ b) :
    ∃ P : Mix d h, Uniform (lift P) d ∧ Above (lift P) T a ∧ Above (flip (lift P)) T a := by sorry

theorem separation :
    ∃ (E : Label (ZMod 17) → Label (ZMod 17) → Prop) (P : Mix 18 290),
      Quadrangle E 17 ∧ Beats E (lift P) 18 36 9 := by sorry

end QuadrangleLiftChallenge
