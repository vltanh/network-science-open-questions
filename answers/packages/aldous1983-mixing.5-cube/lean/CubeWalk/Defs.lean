module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CubeWalk

-- BEGIN SHARED DEFINITIONS
/-- Coordinates of a turn on the outer layers of an axis. -/
abbrev Axis := Fin 4 × Fin 4

/-- The middle layer gives a diagonal in the frame of the centers. -/
def first (face : Bool) (z : Axis) : Bool :=
  decide (z ≠ (0, 0) ∧ (z.1 = 0 ∨ z.2 = 0 ∨ (face = false ∧ z.1 = z.2)))

/-- Multiplicities of returns, first-kind and second-kind neighbors. -/
def row (face : Bool) (z : Axis) : ℕ × ℕ × ℕ :=
  let s := (univ : Finset Axis).filter (fun v => first face v)
  (#(s.filter fun v => z + v = 0), #(s.filter fun v => first face (z + v)),
   #(s.filter fun v => z + v ≠ 0 ∧ ¬first face (z + v)))

/-- Inner product in real coordinates. -/
def ip {ι : Type} [Fintype ι] (f g : ι → ℝ) := ∑ i, f i * g i

/-- Projection onto the complement of the vectors fixed by one face. -/
def IsProjection {ι : Type} [Fintype ι] (D : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ f g, ip f (D g) = ip (D f) (D g)

/-- The average over the three nonidentity powers of the turn. -/
def average {ι : Type} (D : (ι → ℝ) → ι → ℝ) (u : ι → ℝ) :=
  fun i => u i - 4 / 3 * D u i

/-- One-face energy. -/
def cost {ι : Type} [Fintype ι] (D : (ι → ℝ) → ι → ℝ) (u : ι → ℝ) :=
  4 / 3 * ip (D u) (D u)

/-- Loss bound for a product at aggregate energy B. -/
def loss (B : ℝ) := 3 * B / (1 + 3 / 2 * B)

/-- Positive contribution of one sphere to the inverse rank bound. -/
def volume (s c H : ℝ) := max 0 (s - c * H) ^ 2 / s

/-- Quadratic form of a real matrix. -/
def form {ι : Type} [Fintype ι] (A : ι → ι → ℝ) (u : ι → ℝ) :=
  ∑ i, ∑ j, A i j * u i * u j

/-- A scaled diagonal minus the matrix and its proposed Gram certificate. -/
def defect {ι : Type} (A G : ι → ι → ℝ) (i j : ι) :=
  (if i = j then (31 : ℝ) / 32 else 0) - A i j - G i j

/-- Aldous's distance threshold. -/
def threshold := 1 / (2 * Real.exp 1)

end CubeWalk
-- END SHARED DEFINITIONS
