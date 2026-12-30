module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset Filter
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace OrderTies

/-- A letter in the geometric expansion at time t. With a middle edge the
two turns are at opposite endpoints. Otherwise there is one turn. -/
structure Letter (V E : Type) where
  t : ℕ
  u : V
  v : V
  i : E
  j : E
  middle : Option E

variable {V E : Type}

/-- Edge incidences actually inspected by this letter. -/
def Letter.ports (a : Letter V E) : List (V × E) :=
  [(a.u,a.i),(a.v,a.j)] ++
    match a.middle with
    | none => []
    | some g => [(a.u,g),(a.v,g)]

/-- A turn forbids a loop. A pair of turns forbids a repeated edge. -/
def Letter.fires (r : E → ℕ) (a : Letter V E) : Prop :=
  a.i ≠ a.j ∧ r a.i ≤ a.t ∧ r a.j ≤ a.t ∧
    match a.middle with
    | none => a.u = a.v
    | some g => a.u ≠ a.v ∧ a.t < r g

/-- Change the vertex and site names, retaining the time and middle role. -/
def Letter.move (s : Equiv.Perm V) (p : Equiv.Perm E) (a : Letter V E) : Letter V E :=
  ⟨a.t, s a.u, s a.v, p a.i, p a.j, a.middle.map p⟩

/-- Every test in the word fires, uses real incidences and avoids the frontier. -/
def allowed (inc cut : V × E → Prop) (r : E → ℕ) (w : List (Letter V E)) : Prop :=
  ∀ a ∈ w, a.fires r ∧ ∀ b ∈ a.ports, inc b ∧ ¬ cut b

/-- The cut and layer marks inspected by a word, with multiplicities. -/
def marks {C : Type} (tag : V × E → C) (w : List (Letter V E)) : List C :=
  (w.flatMap Letter.ports).map tag

/-- Each forbidden pair has two orientations. Each oriented letter has half the coefficient. -/
def weight (w : List (Letter V E)) : ℝ :=
  (w.map fun a => (2 * (a.t : ℝ) * (2 * a.t - 1))⁻¹).prod

/-- Sum of terms with a prescribed value of a statistic. -/
def fibre {Ω I : Type} [Fintype Ω] (p : Ω → ℝ) (f : Ω → I) (i : I) : ℝ :=
  ∑ x, if f x = i then p x else 0

/-- First differing increment with room for all subsequent increments on the
smaller branch and for the width of the test interval. -/
def ahead {J : Type} [Fintype J] [LinearOrder J] (w : ℝ) (f g : J → ℝ) : Prop :=
  ∃ j, (∀ k, k < j → f k = g k) ∧
    f j + (∑ k ∈ univ.filter (j < ·), f k) + w < g j

/-- An interval test on a successful common experiment. -/
def hit {I Ω J : Type} [Fintype J] (base : Ω → ℝ) (Y : Ω → I → J → ℝ)
    (good : Ω → Prop) (x w : ℝ) (o : Ω) (i : I) : Prop :=
  good o ∧ base o + (∑ j, Y o i j) ∈ Set.Icc x (x + w)

/-- Probability of an interval for a finite measure and statistic. -/
def window {G : Type} [Fintype G] (u z : G → ℝ) (x w : ℝ) : ℝ :=
  ∑ g, if z g ∈ Set.Icc x (x + w) then u g else 0

/-- Add the product of the unused margins, normalized by their common mass. -/
def fill {I J : Type} [Fintype I] [Fintype J]
    (p : I → ℝ) (q : J → ℝ) (a : I → J → ℝ) (d : ℝ) (i : I) (j : J) : ℝ :=
  a i j + (p i - ∑ k, a i k) * (q j - ∑ k, a k j) / d

/-- A finite switching experiment. For every set of graphs, its reference mass is
covered up to ε by successful draws. The increments Y are ordered along the
cycle lengths. The components are indexed by the strata in a finite box. -/
def represented {G : Type} [Fintype G] (u z : G → ℝ) (w B ε : ℝ) : Prop :=
  ∃ (a b l : ℕ) (p : Fin a → ℝ) (μ base : Fin b → ℝ)
    (Y : Fin b → Fin a → Fin l → ℝ) (draw : Fin b → Fin a → G) (good : Fin b → Prop),
    (∀ i, 0 ≤ p i ∧ p i ≤ B) ∧ (∑ i, p i) ≤ 1 ∧
    (∀ o, 0 ≤ μ o) ∧ (∑ o, μ o) = 1 ∧
    (∀ o, good o → ∀ i, z (draw o i) = base o + ∑ j, Y o i j) ∧
    (∀ o, good o → ∀ i j, 0 ≤ Y o i j) ∧
    (∀ o, good o → ∀ i k, i ≠ k →
      ahead w (Y o i) (Y o k) ∨ ahead w (Y o k) (Y o i)) ∧
    (∀ A : G → Prop, (∑ g, if A g then u g else 0) ≤
      ε + ∑ i, p i * (∑ o, if good o ∧ A (draw o i) then μ o else 0))

end OrderTies
-- END SHARED DEFINITIONS
