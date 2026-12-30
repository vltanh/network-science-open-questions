module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace MeshWalk

/-- Vertical lift for the signed displacements of one projected prefix. -/
def height {X : Type} [Fintype X] (a : X → ℤ) (s : X → ℤ) : ℤ :=
  ∑ x, a x * s x

/-- The heights of the prefixes meet every residue under every choice of columns. -/
def allFloors {X T : Type} [Fintype X] (k : ℤ) (a : T → X → ℤ) : Prop :=
  ∀ s : X → ℤ, (∀ x, s x = 1 ∨ s x = -1) →
    ∀ r : ℤ, ∃ t, k ∣ height (a t) s - r

/-- At a column, equal directions in the two walks give the positive diagonal. -/
def relative {X : Type} (s t : X → Bool) : X → Bool :=
  fun x => s x ^^ t x

/-- The conditional product transition with positive and negative increments.
The values are ordered as (++), (+-), (-+), (--). -/
def diagonal (s t : Bool) (a b c d : ℝ) : ℝ :=
  if s = t then (a+d)/2 else (b+c)/2

/-- Applying a factor to rows and then to columns. -/
def tensor {I : Type} (D : (I → ℝ) → I → ℝ) (u : I → I → ℝ) (i j : I) : ℝ :=
  D (fun r => D (u r) j) i

/-- Unnormalized real pairing. -/
def pair {I : Type} [Fintype I] (u v : I → ℝ) : ℝ :=
  ∑ i, u i * v i

/-- Two-sided quadratic estimate for a symmetric operator. -/
def bounded {I : Type} [Fintype I] (Q : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (ρ : ℝ) : Prop :=
  ∀ f, -ρ * pair f f ≤ pair f (Q f) ∧ pair f (Q f) ≤ ρ * pair f f

end MeshWalk
-- END SHARED DEFINITIONS
