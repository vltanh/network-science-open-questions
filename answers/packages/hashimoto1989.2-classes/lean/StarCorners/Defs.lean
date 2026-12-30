module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset Polynomial Matrix
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace StarCorners

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def E : Mat := !![1, 0; 0, 0]

def F (c : ℂ) : Mat := !![c, 1; c * (1 - c), 1 - c]

def change (b : ℂ) : Mat := !![1, 0; 0, b]

def irreducible (P Q : Mat) : Prop :=
  ∀ W : Submodule ℂ (Fin 2 → ℂ), (∀ v ∈ W, P.mulVec v ∈ W) →
    (∀ v ∈ W, Q.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

variable {A : Type} [Ring A] [Algebra ℂ A]

def corner (p q : A) (f : Polynomial ℂ) : A :=
  p * aeval (p * q * p) f

def allowed (p q : A) (c : ℂ) : Prop :=
  ∀ f : Polynomial ℂ, corner p q f = 0 → f.eval c = 0

def realizes (p q : A) (c : ℂ) : Prop :=
  ∃ φ : A →ₐ[ℂ] Mat, φ p = E ∧ φ q = F c

def paired (p q : A) (c : ℂ) : Subalgebra ℂ (A × Mat) :=
  Algebra.adjoin ℂ {(p, E), (q, F c)}

def average {ι : Type} (s : Finset ι) (x : ι → ℂ) (i : ι) : ℂ :=
  if i ∈ s then (∑ j ∈ s, x j) / s.card else 0

def liftSide {V I : Type} [Fintype I] (v : I → V) (a : Finset V)
    (d : ℕ) (x : I → ℂ) (i : I) : ℂ :=
  if v i ∈ a then (∑ j, if v j = v i then x j else 0) / d else 0

def classSum {V W I : Type} [Fintype I] (v : I → V) (w : I → W)
    (a : Finset V) (x : W → ℂ) (u : V) : ℂ :=
  if u ∈ a then ∑ j, if v j = u then x (w j) else 0 else 0

def pull {V I : Type} (v : I → V) (x : V → ℂ) : I → ℂ := fun i => x (v i)

end StarCorners
-- END SHARED DEFINITIONS
