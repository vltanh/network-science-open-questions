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

open StarCorners
open scoped Classical

namespace StarCornersChallenge

theorem averageAgain {ι : Type} (s : Finset ι) (x : ι → ℂ) :
    average s (average s x) = average s x := by sorry

theorem incidence {V W I : Type} [Fintype I] (v : I → V) (w : I → W)
    (a : Finset V) (b : Finset W) (d e : ℕ) (x : V → ℂ) (i : I) :
    liftSide v a d (liftSide w b e (pull v x)) i =
      classSum v w a (classSum w v b x) (v i) / ((d : ℂ) * e) := by sorry

theorem axisTest (Y : Mat) : irreducible E Y ↔ Y 0 1 ≠ 0 ∧ Y 1 0 ≠ 0 := by sorry

theorem normalize (Y : Mat) (hy : Y * Y = Y) (hs : irreducible E Y) :
    Y 0 0 ≠ 0 ∧ Y 0 0 ≠ 1 ∧ Y 0 1 ≠ 0 ∧
    change (Y 0 1) * Y = F (Y 0 0) * change (Y 0 1) := by sorry

theorem standard (c : ℂ) :
    E * E = E ∧ F c * F c = F c ∧ E * F c * E = c • E ∧
    (irreducible E (F c) ↔ c ≠ 0 ∧ c ≠ 1) := by sorry

theorem sandwich {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (hq : q * q = q)
    (x : A) (hx : x ∈ Algebra.adjoin ℂ ({p,q} : Set A)) :
    ∃ f : Polynomial ℂ, p * x * p = corner p q f := by sorry

theorem scalarEval (c : ℂ) (f : Polynomial ℂ) : corner E (F c) f = f.eval c • E := by sorry

theorem detect {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (hq : q * q = q) (c : ℂ) (hc : c ≠ 0) (ho : c ≠ 1)
    (ha : allowed p q c) (Y : Mat) (hy : (0,Y) ∈ paired p q c) : Y = 0 := by sorry

theorem classify {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (hq : q * q = q) (c : ℂ) (hc : c ≠ 0) (ho : c ≠ 1)
    (hgen : Algebra.adjoin ℂ ({p,q} : Set A) = ⊤) :
    realizes p q c ↔ allowed p q c := by sorry

theorem rootTest {A : Type} [Ring A] [Algebra ℂ A] (p q : A) (g : Polynomial ℂ)
    (hg : g.Monic) (hz : corner p q g = 0)
    (hmin : ∀ f : Polynomial ℂ, corner p q f = 0 → f ≠ 0 → g.natDegree ≤ f.natDegree)
    (c : ℂ) : allowed p q c ↔ g.eval c = 0 := by sorry

theorem finiteTest {V : Type} [AddCommGroup V] [Module ℂ V]
    (P Q : Module.End ℂ V) (U : Submodule ℂ V) (c : ℂ) (hc : c ≠ 0) (ho : c ≠ 1)
    (hq : ∀ x, Q (Q x) = Q x) (v : V) (hv : P v = v) :
    (v ∈ U ∧ Q v ∈ U ∧ P (Q v) = c • v) ↔
    (∃ w ∈ U, v ∈ U ∧ P w = 0 ∧ Q v = c • v + (c * (1-c)) • w ∧
      Q w = v + (1-c) • w) := by sorry

theorem scalarQuotient {A : Type} [Ring A] [Algebra ℂ A]
    (h : Function.Surjective (algebraMap ℂ A)) :
    Nonempty (A →ₐ[ℂ] ℂ) ↔ (1 : A) ≠ 0 := by sorry

theorem polynomialTest {A : Type} [Ring A] [Algebra ℂ A] (p q : A)
    (hp : p * p = p) (hq : q * q = q)
    (hgen : Algebra.adjoin ℂ ({p,q} : Set A) = ⊤) :
    ∃ g : Polynomial ℂ, (g = 0 ∨ g.Monic) ∧ corner p q g = 0 ∧
      ∀ c : ℂ, c ≠ 0 → c ≠ 1 → (realizes p q c ↔ g.eval c = 0) := by sorry

end StarCornersChallenge
