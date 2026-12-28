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

/-!
# Edge statistics under changes of measure

The comparison concerns a finite change of a resolvent,
the variational displacement of extreme eigenvalues, the
effect of likelihood approximations and the elimination
of interior variables. The probabilistic limits and
applications to graph covers are manuscript arguments.
-/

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

open LiftEdges

namespace LiftEdgesChallenge

theorem margin (t k : ℝ) (ht : 0 < t) (hu : t < 1) (hk : k ≤ 2) :
    0 < (1-t)^2 ∧ (1-t)^2 ≤ 2 - (1 + (1-k)*t^2) - k*t := by sorry

theorem update {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    (A G : Matrix V V ℂ) (U : Matrix V I ℂ) (B : Matrix I V ℂ) (C : Matrix I I ℂ)
    (hg : A * G = 1) (hc : (1 + B * G * U) * C = 1) :
    (A + U * B) * (G - G * U * C * B * G) = 1 := by sorry

theorem projector {I : Type} [Fintype I] (a u : I → ℝ) (j : I)
    (h M : ℝ) (hh : 0 < h)
    (hm : ∑ i, u i ^ 2 * h / ((a i - a j)^2 + h^2) ≤ M) :
    u j ^ 2 ≤ M*h := by sorry

theorem span {V : Type} (j : ℕ) (u : Fin j → V → ℝ) (c : Fin j → ℝ) (h : ℝ)
    (hu : ∀ i v, u i v ^ 2 ≤ h) (hc : en c = 1) (v : V) :
    (combine u c v)^2 ≤ j * h := by sorry

theorem motion {V : Type} [Fintype V] (A B : V → V → ℝ) (j : ℕ) (a b h : ℝ)
    (ha : edge A j a h) (hb : edge B j b h) :
    |a-b| ≤ size A B * (j*h) := by sorry

theorem residual {V : Type} [Fintype V] (p L g : V → ℝ) :
    error p L g = test p L L - 2*test p L g + test p g g := by sorry

theorem tilt {V : Type} [Fintype V] (p L g z : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hn : ∑ i, p i = 1) (hz : ∀ i, |z i| ≤ 1) (b : ℝ) :
    |test p L z - b| ≤ Real.sqrt (error p L g) + |test p g z - b| := by sorry

theorem planting {V W : Type} [Fintype V] [Fintype W] (p L z : V → ℝ)
    (r : W → ℝ) (s t : W → V)
    (hr : ∀ i, 0 ≤ r i)
    (hs : ∀ i, ∑ j, (if s j = i then r j else 0) = p i)
    (ht : ∀ i, ∑ j, (if t j = i then r j else 0) = p i * L i) :
    |test p L z - ∑ i, p i * z i| ≤ ∑ j, r j * |z (t j) - z (s j)| := by sorry

theorem square {V W : Type} [Fintype V] [Fintype W]
    (A : V → V → ℝ) (B : V → W → ℝ) (D : W → W → ℝ) (T : (V → ℝ) → W → ℝ)
    (hd : ∀ y z, pair D y z = pair D z y) (ht : response B D T)
    (x : V → ℝ) (y : W → ℝ) :
    block A B D x y =
      pair A x x - pair B x (T x) + pair D (y - T x) (y - T x) := by sorry

theorem elimination {V W : Type} [Fintype V] [Fintype W]
    (A : V → V → ℝ) (B : V → W → ℝ) (D : W → W → ℝ) (T : (V → ℝ) → W → ℝ)
    (hd : ∀ y z, pair D y z = pair D z y) (ht : response B D T)
    (hn : ∀ y, 0 ≤ pair D y y) :
    (∀ x y, 0 ≤ block A B D x y) ↔ (∀ x, pair B x (T x) ≤ pair A x x) := by sorry

theorem threshold (a b : ℝ) (hb : 0 < b) (C : Set ℝ) (r : ℝ)
    (hr : IsLUB C r) : (∀ x ∈ C, 0 ≤ a - b*x) ↔ b*r ≤ a := by sorry

end LiftEdgesChallenge
