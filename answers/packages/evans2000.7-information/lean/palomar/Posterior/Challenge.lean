module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace Posterior

variable {X Y : Type} [Fintype X] [Fintype Y]

def output (a : X → ℝ) (p : X → Y → ℝ) (y : Y) : ℝ := ∑ x, a x * p x y

def score (a : X → ℝ) (p : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  Real.log (p x y) - Real.log (output a p y)

def average (a : X → ℝ) (p f : X → Y → ℝ) : ℝ :=
  ∑ x, a x * ∑ y, p x y * f x y

def info (a : X → ℝ) (p : X → Y → ℝ) : ℝ := average a p (score a p)

def submodular [Lattice Y] (f : Y → ℝ) : Prop :=
  ∀ y z, f (y ⊓ z) + f (y ⊔ z) ≤ f y + f z

def dominates [Lattice Y] (p q : X → Y → ℝ) : Prop :=
  ∀ (x : X) (f : Y → ℝ), submodular f → ∑ y, p x y * f y ≤ ∑ y, q x y * f y

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]

def marginal (p : X → (∀ i, A i) → ℝ) (i : ι) (x : X) (z : A i) : ℝ :=
  ∑ y, if y i = z then p x y else 0

def separate (p : X → (∀ i, A i) → ℝ) (x : X) (y : ∀ i, A i) : ℝ :=
  ∏ i, marginal p i x (y i)

end Posterior
-- END SHARED DEFINITIONS

open Posterior
open scoped Classical

namespace PosteriorChallenge

theorem properScore {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
    (a : X → ℝ) (p q : X → Y → ℝ)
    (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y) :
    average a q (score a p) ≤ info a q := by sorry

theorem comparison {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Lattice Y]
    (a : X → ℝ) (p q : X → Y → ℝ)
    (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y)
    (hd : dominates p q) (hs : ∀ x, submodular (score a p x)) :
    info a p ≤ info a q := by sorry

theorem defect {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Lattice Y]
    (a : X → ℝ) (p q : X → Y → ℝ)
    (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y) (hq : ∀ x y, 0 < q x y)
    (hd : dominates p q) (b : X → Y → ℝ)
    (hs : ∀ x, submodular (fun y ↦ score a p x y - b x y)) :
    info a p - info a q ≤ average a p b - average a q b := by sorry

theorem productBound {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (a : X → ℝ) (p : X → (∀ i, A i) → ℝ) (ha : ∀ x, 0 < a x) (h : ∑ x, a x = 1)
    (hp : ∀ x y, 0 < p x y) (hrow : ∀ x, ∑ y, p x y = 1) :
    info a (separate p) ≤ ∑ i, info a (marginal p i) := by sorry

theorem subadditive {X ι : Type} [Fintype X] [Nonempty X] [Fintype ι] [DecidableEq ι]
    {A : ι → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, LinearOrder (A i)]
    (a : X → ℝ) (p : X → (∀ i, A i) → ℝ) (ha : ∀ x, 0 < a x) (h : ∑ x, a x = 1)
    (hp : ∀ x y, 0 < p x y) (hrow : ∀ x, ∑ y, p x y = 1)
    (hd : dominates p (separate p)) (hs : ∀ x, submodular (score a p x)) :
    info a p ≤ ∑ i, info a (marginal p i) := by sorry

theorem factorCriterion {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Lattice Y]
    (a : X → ℝ) (p : X → Y → ℝ) (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y)
    (w : X → Y → ℝ) (hw : ∀ x y, 0 < w x y)
    (hr : ∀ x y, a x * p x y / output a p y = w x y / ∑ j, w j y)
    (hm : ∀ x y z, w x (y ⊓ z) * w x (y ⊔ z) = w x y * w x z)
    (hc : ∀ x j y z,
      0 ≤ (w x y * w j (y ⊓ z) - w j y * w x (y ⊓ z)) *
          (w x z * w j (y ⊓ z) - w j z * w x (y ⊓ z))) :
    ∀ x, submodular (score a p x) := by sorry

theorem decouple {Ω U : Type} [Fintype Ω] [Preorder U]
    (p : Ω → ℝ) (u : Ω → U) (v : Ω → ℕ) (n : ℕ)
    (hone : ∑ y, p y = 1) (hv : ∀ y, v y ≤ n)
    (ha : ∀ (g : U → ℝ), Monotone g → ∀ k < n,
      (∑ y, p y * g (u y)) * (∑ y, if k < v y then p y else 0) ≤
      ∑ y, if k < v y then p y * g (u y) else 0)
    (f : U → ℕ → ℝ) (hf : ∀ k < n, Antitone (fun u ↦ f u (k+1) - f u k)) :
    ∑ y, p y * f (u y) (v y) ≤ ∑ y, p y * ∑ z, p z * f (u y) (v z) := by sorry

theorem exactCriterion {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Lattice Y]
    (a : X → ℝ) (p : X → Y → ℝ) (ha : ∀ x, 0 < a x) (hp : ∀ x y, 0 < p x y) :
    (∀ x, submodular (score a p x)) ↔
    (∀ q : X → Y → ℝ, (∀ x y, 0 < q x y) → dominates p q → info a p ≤ info a q) := by sorry

end PosteriorChallenge
