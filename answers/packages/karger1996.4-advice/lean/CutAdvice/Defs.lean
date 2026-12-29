module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace CutAdvice

variable {I : Type} [Fintype I]

/-- Capacity of the crossing edges in the old graph. -/
def cross (w : I → I → ℝ) (S : Finset I) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, w i j

/-- A cut that puts the extra terminals on the same side, away from S. -/
def away (w : I → I → ℝ) (x y : I → ℝ) (S : Finset I) :=
  cross w S + ∑ i ∈ S, (x i + y i)

/-- A separating cut with S on the source side. -/
def splitCost (w : I → I → ℝ) (x y : I → ℝ) (z : ℝ) (S : Finset I) :=
  z + (∑ i ∈ Sᶜ, x i) + (∑ i ∈ S, y i) + cross w S

def offset (w : I → I → ℝ) (x y : I → ℝ) (D : ℝ) (i : I) :=
  (D - (x i + y i + ∑ j, w i j)) / 2

def port (s : I) (K : ℝ) (i : I) : ℝ := if i = s then K else 0

def skew (r : I → I → ℝ) := ∀ i j, r i j = -r j i

def bounded (w r : I → I → ℝ) := ∀ i j, |r i j| ≤ w i j

def balanced (f g : I → ℝ) (r : I → I → ℝ) :=
  ∀ i, ∑ j, r i j = f i - g i

/-- Flows at the terminals are signed from the source and towards the sink. -/
def feasible (w : I → I → ℝ) (x y : I → ℝ) (z : ℝ)
    (r : I → I → ℝ) (f g : I → ℝ) (v : ℝ) :=
  skew r ∧ bounded w r ∧ balanced f g r ∧ |v| ≤ z ∧
    (∀ i, |f i| ≤ x i) ∧ (∀ i, |g i| ≤ y i)

def value (f : I → ℝ) (v : ℝ) := v + ∑ i, f i

/-- Prescribed flow on the internal vertices with no auxiliary edges. -/
def sends (w r : I → I → ℝ) (s t : I) (K : ℝ) :=
  skew r ∧ bounded w r ∧ balanced (port s K) (port t K) r

/-- A decrease of magnitudes without a change of direction. -/
def trims (a b : ℝ) : Prop := min a 0 ≤ b ∧ b ≤ max a 0

end CutAdvice
-- END SHARED DEFINITIONS
