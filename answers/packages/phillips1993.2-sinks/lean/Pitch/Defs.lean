module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Pitch

/-- One edge contributes its signed interval's support function. -/
def charge (a b x : ℝ) : ℝ := a * max x 0 + b * max (-x) 0

/-- Sum of the support functions of the remaining capacities. -/
def bill {E : Type} [Fintype E] (a b x : E → ℝ) : ℝ :=
  ∑ e, charge (a e) (b e) (x e)

/-- Net deliveries at the vertices, with negative values for injection. -/
def delivery {V E : Type} [Fintype E] (u v : E → V) (f : E → ℝ) (i : V) : ℝ :=
  ∑ e, ((if v e = i then f e else 0) - (if u e = i then f e else 0))

/-- First strict improvement in priority order. -/
def earlier {I : Type} [LinearOrder I] (x y : I → ℝ) : Prop :=
  ∃ i, x i < y i ∧ ∀ j, j < i → x j = y j

/-- Coordinates supported on the nonzero entries of x. -/
def inside {E : Type} (x y : E → ℝ) : Prop :=
  ∀ e, x e = 0 → y e = 0

/-- A minimum bill with no minimizing field of strictly smaller support. -/
def sparseOpt {E : Type} [Fintype E] (F : (E → ℝ) → Prop) (a b x : E → ℝ) : Prop :=
  F x ∧ ∀ y, F y →
    bill a b x ≤ bill a b y ∧ (bill a b y ≤ bill a b x → inside x y → inside y x)

/-- Sum occurrence amounts over each original edge. -/
def collect {E O : Type} [Fintype O] (edge : O → E) (z : O → ℝ) (e : E) : ℝ :=
  ∑ i, if edge i = e then z i else 0

/-- A residual capacity law on the permitted interval of spends. -/
def law (D : ℝ) (a : ℝ → ℝ) : Prop :=
  (∀ z, 0 ≤ z → z ≤ D → 0 ≤ a z) ∧
    (∀ x y, 0 ≤ x → x ≤ y → y ≤ D → a y ≤ a x)

end Pitch
-- END SHARED DEFINITIONS
