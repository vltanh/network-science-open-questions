module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace SwapEnergy

variable {V : Type}

abbrev Config (V : Type) := V → Bool

/-- Exchange the entries at two coordinates. -/
def turn (w i : V) (x : Config V) : Config V := x ∘ Equiv.swap w i

def diff (f : Config V → ℝ) (w i : V) (x : Config V) := f x - f (turn w i x)

variable [Fintype V]

def UnitMass (f : Config V → ℝ) : Prop := ∑ x, f x ^ 2 = 1

def energy (f : Config V → ℝ) (w i : V) := ∑ x, f x * diff f w i x

def row (a b : V → ℝ) := ∑ i, a i * b i

def pair (E : V → V → ℝ) (a b : V → ℝ) := ∑ i, ∑ j, a i * b j * E i j

def total (G E : V → V → ℝ) := ∑ w, row (G w) (E w)

def paths (G : V → V → ℝ) (i j : V) := row (G i) (G j)

/-- A symmetric weighted adjacency array with edge weights in the unit interval. -/
structure Regular (G : V → V → ℝ) (d : ℝ) : Prop where
  sym : ∀ i j, G i j = G j i
  nn : ∀ i j, 0 ≤ G i j
  cap : ∀ i j, G i j ≤ 1
  mass : ∀ i, ∑ j, G i j = d

def Bound (G : V → V → ℝ) (c : ℝ) : Prop := ∀ i j, i ≠ j → paths G i j ≤ c

def factor (d : ℝ) := 3 * (d+1)^2 + d^2

def saving (d c : ℝ) := (d-1)*(d-c)

/-- Exclusion eigen-equation multiplied through by the directed proposal count. -/
def Mode (f : Config V → ℝ) (G : V → V → ℝ) (d r β : ℝ) : Prop :=
  ∀ x, (∑ w, ∑ i, G w i * diff f w i x) = 2*r*d*(1-β)*f x

/-- Increasing moves, trial magnitudes and the size statistic. -/
structure Trial (A : V → V → ℝ) (u j : V → ℝ) (m d t : ℝ) : Prop where
  nn : ∀ x y, 0 ≤ A x y
  pos : ∀ x, 0 ≤ u x
  unit : ∑ x, u x ^ 2 = 1
  free : ∀ x, m - (2*d-1)*j x ≤ ∑ y, A x y
  extend : ∀ x y, 0 < A x y → t * u x ≤ u y
  mark : ∀ y, j y * u y ^ 2 = ∑ x, A x y * (t * u x) ^ 2

end SwapEnergy
-- END SHARED DEFINITIONS

open SwapEnergy
open scoped Classical

namespace SwapEnergyChallenge

theorem correlation {V : Type} [Fintype V] (f : Config V → ℝ) (w i j : V) :
    2 * (∑ x, diff f w i x * diff f w j x) =
      energy f w i + energy f w j - energy f i j +
        (if i = j then 2 * energy f w i else 0) := by sorry

theorem square {V : Type} [Fintype V] (f : Config V → ℝ) (w : V) (a : V → ℝ)
    (q : ℝ) (hf : UnitMass f) :
    2 * (2*q - ∑ i, a i) * row a (energy f w) + pair (energy f) a a ≤
      2 * q^2 + 2 * row (fun i => a i ^ 2) (energy f w) := by sorry

theorem star {V : Type} [Fintype V] (f : Config V → ℝ) (w : V) (a : V → ℝ)
    (c : ℝ) (hf : UnitMass f) (hc : 0 < c) (hn : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ≤ c) :
    row a (energy f w) ≤ (∑ i, a i) + c := by sorry

theorem triple {V : Type} [Fintype V] (f : Config V → ℝ) (G : V → V → ℝ)
    (d c : ℝ) (hf : UnitMass f) (hd : 3 ≤ d) (hc : 0 ≤ c)
    (hg : Regular G d) (hb : Bound G c) :
    (∑ w, pair (energy f) (G w) (paths G w)) ≤
      Fintype.card V * (d^3 + d + c*(d-1)) := by sorry

theorem deficit {V : Type} [Fintype V] (f : Config V → ℝ) (G : V → V → ℝ)
    (d c : ℝ) (hf : UnitMass f) (hd : 3 ≤ d) (hc : 0 ≤ c)
    (hg : Regular G d) (hb : Bound G c) :
    factor d * total G (energy f) ≤
      Fintype.card V * ((d+1)*factor d - saving d c) := by sorry

theorem exclusion {V : Type} [Fintype V] (f : Config V → ℝ) (G : V → V → ℝ)
    (d c r β : ℝ) (hf : UnitMass f) (hd : 3 ≤ d) (hc : 0 ≤ c)
    (hg : Regular G d) (hb : Bound G c) (hm : Mode f G d r β) :
    Fintype.card V * saving d c - (Fintype.card V * (d+1) - 2*r*d) * factor d ≤
      2*r*d*factor d*β := by sorry

theorem matching {V : Type} [Fintype V] (A : V → V → ℝ) (u j : V → ℝ)
    (m d t : ℝ) (hd : 1 ≤ d) (ht : 0 ≤ t) (h : Trial A u j m d t) :
    m * (1+t)^2 ≤ (1+(2*d-1)*t^2) * (∑ x, ∑ y, A x y * (u x + u y)^2) := by sorry

end SwapEnergyChallenge
