module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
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

namespace LiftEdges

variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]

/-- Square of the Euclidean norm. -/
def en (x : V → ℝ) := ∑ i, x i ^ 2

/-- Linear combination of a family of vectors. -/
def combine (u : I → V → ℝ) (c : I → ℝ) (v : V) := ∑ i, c i * u i v

/-- A family of orthonormal columns, expressed by norm preservation. -/
def frame (u : I → V → ℝ) := ∀ c, en (combine u c) = en c

/-- Bilinear form with a rectangular coefficient matrix. -/
def pair (A : V → W → ℝ) (x : V → ℝ) (y : W → ℝ) :=
  ∑ i, ∑ j, x i * A i j * y j

/-- Entrywise distance, counting both orientations. -/
def size (A B : V → V → ℝ) := ∑ i, ∑ j, |A i j - B i j|

/-- Max-min certificate with a coordinate bound on an attaining frame. -/
def edge (A : V → V → ℝ) (j : ℕ) (a h : ℝ) :=
  (∃ u : Fin j → V → ℝ, frame u ∧ (∀ i v, (u i v)^2 ≤ h) ∧
    ∀ c, en c = 1 → a ≤ pair A (combine u c) (combine u c)) ∧
  (∀ u : Fin j → V → ℝ, frame u → ∃ c, en c = 1 ∧
    pair A (combine u c) (combine u c) ≤ a)

/-- Test integral in a finite measure, with density and observable. -/
def test (p L z : V → ℝ) := ∑ i, p i * L i * z i

/-- Squared error of a likelihood approximation in the original measure. -/
def error (p L g : V → ℝ) := ∑ i, p i * (L i - g i)^2

/-- Quadratic form on a center and an interior with off-diagonal block -B. -/
def block (A : V → V → ℝ) (B : V → W → ℝ) (D : W → W → ℝ)
    (x : V → ℝ) (y : W → ℝ) :=
  pair A x x - 2 * pair B x y + pair D y y

/-- Eliminating the interior means solving the linear equations for each center input. -/
def response (B : V → W → ℝ) (D : W → W → ℝ) (T : (V → ℝ) → W → ℝ) :=
  ∀ x y, pair D (T x) y = pair B x y

end LiftEdges
