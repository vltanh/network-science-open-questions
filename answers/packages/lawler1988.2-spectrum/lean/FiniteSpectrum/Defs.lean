module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace FiniteSpectrum

abbrev Kernel (X : Type) := (X → ℝ) → X → ℝ

variable {X : Type} [Fintype X]

def avg (μ f : X → ℝ) : ℝ := ∑ x, μ x * f x

/-- A nonnegative unital linear operator preserving a strictly positive law. -/
structure Stationary (P : Kernel X) (μ : X → ℝ) : Prop where
  pos : ∀ x, 0 < μ x
  norm : ∑ x, μ x = 1
  one : ∀ x, P (fun _ => 1) x = 1
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → ∀ x, P f x ≤ P g x
  add : ∀ f g x, P (fun y => f y + g y) x = P f x + P g x
  mul : ∀ (a : ℝ) f x, P (fun y => a * f y) x = a * P f x
  inv : ∀ f, avg μ (P f) = avg μ f

def Binary (g : X → ℝ) : Prop := ∀ x, g x = 0 ∨ g x = 1

def energy (P : Kernel X) (μ g f : X → ℝ) : ℝ :=
  ∑ x, μ x * (g x * (f x - P f x))

def spread (μ g : X → ℝ) : ℝ := avg μ g * (1 - avg μ g)

def lower (P : Kernel X) (μ : X → ℝ) (k : ℝ) : Prop :=
  ∀ g, Binary g → k * spread μ g ≤ energy P μ g g

/-- Lower bound and an attaining cut of strictly positive variance. -/
def exactCut (P : Kernel X) (μ : X → ℝ) (k : ℝ) : Prop :=
  lower P μ k ∧ ∃ g, Binary g ∧ 0 < spread μ g ∧ k * spread μ g = energy P μ g g

def spot (y x : X) : ℝ := if x = y then 1 else 0

/-- The normalized Green matrix for the generator I − P. -/
structure Green (P : Kernel X) (μ : X → ℝ) (G : X → X → ℝ) : Prop where
  rows : ∀ x, ∑ y, G x y = 0
  cols : ∀ x y, G x y - P (fun z => G z y) x = spot y x - μ y

def tr (G : X → X → ℝ) : ℝ := ∑ y, G y y

def exitSum (P : Kernel X) : ℝ := ∑ x, (1 - P (spot x) x)

/-- A constant image after d steps, equivalent to nilpotence modulo constants. -/
def forgets (P : Kernel X) (d : ℕ) : Prop :=
  ∀ f x y, (P^[d] f) x = (P^[d] f) y

abbrev Sites (d l : ℕ) := Fin d ⊕ Fin l

variable {d l : ℕ}

def sink (f : Sites d l → ℝ) : ℝ := (∑ j, f (.inr j)) / l

def read (f : Sites d l → ℝ) (i : ℕ) : ℝ :=
  if h : i < d then f (.inl ⟨i,h⟩) else sink f

/-- The clock stops in a block whose next value is uniformly sampled. -/
def tick (f : Sites d l → ℝ) : Sites d l → ℝ
  | .inl i => read f (i.val + 1)
  | .inr _ => sink f

def step (r : ℝ) (B : (Sites d l → ℝ) → ℝ) : Kernel (Sites d l) :=
  fun f x => B f + r * tick f x

def age (r : ℝ) : Kernel (Sites d 1) :=
  step r (fun f => (1-r) * read f 0)

def weights (r : ℝ) : Sites d 1 → ℝ
  | .inl i => (1-r) * r^i.val
  | .inr _ => r^d

def duration (d : ℕ) (r : ℝ) : ℝ := ∑ i ∈ range d, r^i

def ratio (l : ℕ) : ℝ := (l : ℝ) / (l+1)

def clock : Kernel (Sites d l) :=
  step (ratio l) fun f =>
    (ratio l * read f 0 + (1 - ratio l) * ∑ i, f (.inl i)) / ((d : ℝ) + l)

def uniform (_ : Sites d l) : ℝ := 1 / ((d : ℝ) + l)

def initial : Sites d l → ℝ
  | .inl _ => 1
  | .inr _ => 0

/-- Real and imaginary parts of the eigenvector equation on the mean-zero space. -/
def mode (P : Kernel X) (μ : X → ℝ) (a x y : ℝ) : Prop :=
  ∃ f g, avg μ f = 0 ∧ avg μ g = 0 ∧ (∃ i, f i ≠ 0 ∨ g i ≠ 0) ∧
    (∀ i, a * (f i - P f i) = x * f i - y * g i) ∧
    (∀ i, a * (g i - P g i) = y * f i + x * g i)

def restart (μ : X → ℝ) : Kernel X := fun f _ => avg μ f

end FiniteSpectrum
