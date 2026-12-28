module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace DelayLayout

/-- A profile is an average of translated values at the finer scale.
The translations may vary with scale. -/
structure Profile (X : Type) where
  u : ℕ → X → ℝ
  move : ℕ → Fin 4 → Equiv.Perm X
  mean : ∀ k x, ∑ a, u k (move k a x) = 4 * u (k+1) x
  bound : ∀ x, |u 0 x| ≤ 1

variable {X I : Type}

def energy [Fintype X] (p : Profile X) (k : ℕ) : ℝ := ∑ x, (p.u k x)^2

def contrast (p : Profile X) (k : ℕ) (x : X) : ℝ :=
  ∑ a, (p.u k (p.move k a x) - p.u (k+1) x)^2

/-- Tests use translated, weighted profile contrasts. -/
structure Tests (X I : Type) where
  profile : I → Profile X
  shift : I → ℕ → Equiv.Perm X
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i

def score [Fintype I] (b : Tests X I) (x : X) (k : ℕ) : ℝ :=
  ∑ i, b.weight i * contrast (b.profile i) k (b.shift i k x)

/-- Duplicate each half of an interval to give four entries. -/
def halves (a b : ℝ) (i : Fin 4) : ℝ := if i.val < 2 then a else b

/-- Distances from a fixed origin along a finite path, with a bound
on each outward step. Values past the final vertex may be constant. -/
structure Journey where
  d : ℕ → ℝ
  bound : ℕ → ℝ
  base : ℝ
  t : ℕ → ℕ
  start : d 0 = 0
  step : ∀ i, d (i+1) - d i ≤ bound i
  pos : 0 < base

def radius (r : Journey) (k : ℕ) : ℝ := r.base * 2^k

def first (r : Journey) (k : ℕ) : Prop :=
  radius r k ≤ r.d (r.t k) ∧ ∀ i < r.t k, r.d i < radius r k

def jump (r : Journey) (L k : ℕ) : Prop :=
  ∃ i < r.t (k+1), r.d i < 2 * radius r k ∧
    radius r k ≤ ((L : ℝ) + 1) * r.bound i

/-- A trace of length J+1 with a large excursion relative to the mesh
and squared increments controlled by the local score. -/
def rough (J : ℕ) (M c : ℝ) : Prop :=
  ∃ v : ℕ → ℝ, 1 ≤ 16 * M * |v (J+1) - v 0| ∧
    ∑ j ∈ range (J+1), (v (j+1) - v j)^2 ≤ 2 * c

/-- Offsets for the quadrants of a doubled square. -/
def corner [AddCommGroup X] (v w : X) (a : Fin 4) : X :=
  if a.val = 0 then 0 else if a.val = 1 then v else if a.val = 2 then w else v+w

end DelayLayout
