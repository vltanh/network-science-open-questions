module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace StopRoutes

variable {X I : Type} [Fintype X]

def Point (i z : X) : ℝ := if i = z then 1 else 0

def Prob (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Row multiplication by a transition matrix. -/
def advance (P : X → X → ℝ) (v : X → ℝ) (z : X) : ℝ := ∑ x, v x * P x z

/-- The common stationary row and the left inverse on centered rows. -/
structure Kernel (p : X → ℝ) (P Z : X → X → ℝ) : Prop where
  prob : Prob p
  pos : ∀ z, 0 < p z
  rows : ∀ x, Prob (P x)
  stat : ∀ z, advance P p z = p z
  inv : ∀ x z, Z x z - (∑ y, P x y * Z y z) = Point x z - p z

/-- Centered rows associated to a family of starting laws. -/
structure Starts (p : X → ℝ) (P : X → X → ℝ) (σ G : I → X → ℝ) : Prop where
  prob : ∀ i, Prob (σ i)
  center : ∀ i, ∑ z, G i z = 0
  solve : ∀ i z, G i z - advance P (G i) z = σ i z - p z

def Exit (P : X → X → ℝ) (σ μ v : X → ℝ) : Prop :=
  (∀ z, 0 ≤ v z) ∧ ∀ z, v z - advance P v z = σ z - μ z

def Feasible (P : X → X → ℝ) (σ : I → X → ℝ) (t : ℝ) : Prop :=
  ∃ μ, Prob μ ∧ ∀ i, ∃ v, Exit P (σ i) μ v ∧ ∑ z, v z ≤ t

def Envelope (G : I → X → ℝ) (w : X → ℝ) : Prop :=
  (∀ i z, 0 ≤ G i z + w z) ∧ ∀ z, ∃ i, G i z + w z = 0

def halfDist (Z : X → X → ℝ) (x y : X) : ℝ := (∑ i, |Z x i - Z y i|) / 2

/-- Positive current on a directed edge for a single source. -/
def current (Q Z : X → X → ℝ) (i x y : X) : ℝ :=
  Q x y * max (Z x i - Z y i) 0

structure Distance (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  tri : ∀ i x y, d i y ≤ d i x + d x y

def mean (p : X → ℝ) (d : X → X → ℝ) : ℝ := ∑ x, ∑ y, p x * p y * d x y

def second (p : X → ℝ) (d : X → X → ℝ) : ℝ := ∑ x, ∑ y, p x * p y * d x y ^ 2

def energy (Q d : X → X → ℝ) : ℝ := ∑ x, ∑ y, Q x y * d x y ^ 2

def Poincare (p : X → ℝ) (Q : X → X → ℝ) (t : ℝ) : Prop :=
  ∀ f : X → ℝ, (∑ x, p x * f x ^ 2) - (∑ x, p x * f x) ^ 2 ≤
    t / 2 * energy Q (fun x y => f x - f y)

/-- Paired paths use an arc for at most one orientation of a pair. -/
def arcCost (p : X → ℝ) (d : X → X → ℝ) (uses : X → X → Prop) : ℝ :=
  ∑ x, ∑ y, if uses x y then p x * p y * d x y else 0

end StopRoutes
