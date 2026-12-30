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

open MeshWalk
open scoped Classical

namespace MeshWalkChallenge

theorem discoveryCost (n D t i : ℕ)
    (ht : 2*n + i ≤ t+4) (hi : n ≤ (D-1)*i+2) :
    (D-1)*(2*n) + n ≤ (D-1)*(t+4)+2 := by sorry

theorem necessaryEnergy {X T : Type} [Fintype X] [Fintype T] [Nonempty T]
    (k : ℤ) (a : T → X → ℤ) (hk : 1 ≤ k) (ha : allFloors k a)
    (s : X → ℤ) (hs : ∀ x, s x = 1 ∨ s x = -1)
    (B E : ℝ) (h : ∀ t, (height (a t) s : ℝ)^2 ≤ B^2*E) :
    ((k:ℝ)-1)^2 ≤ 4 * B^2 * E := by sorry

theorem signPairs {X : Type} [Fintype X] (f : (X → Bool) → ℝ) :
    ∑ s : X → Bool, ∑ t : X → Bool, f (relative s t) =
      Fintype.card (X → Bool) * ∑ w : X → Bool, f w := by sorry

theorem verticalStep (s t : Bool) (a b c d : ℝ) :
    diagonal s t a b c d = (a+b+c+d)/4 +
      (if s ^^ t then (-1:ℝ) else 1) * ((a-b-c+d)/4) := by sorry

theorem tensorEstimate {I : Type} [Fintype I] (a : I → ℝ)
    (D : (I → ℝ) → I → ℝ) (u : I → I → ℝ)
    (ha : ∀ i, (a i)^2 ≤ 1)
    (hd : ∀ v, ∑ i, (D v i)^2 ≤ ∑ i, (1-(a i)^2)*(v i)^2) :
    ∑ i, ∑ j, (tensor D u i j)^2 ≤
      ∑ i, ∑ j, (1-a i*a j)^2 * (u i j)^2 := by sorry

theorem complementaryGap (a b e δ h r : ℝ)
    (he : 0 ≤ e) (ha : 0 ≤ a)
    (hδ : δ ≤ 1/1000) (hh : h ≤ 65/100) (hr : r ≤ 1/1000)
    (hu : (1-δ)*a^2 ≤ e*(h+r)*a)
    (hv : 2*b^2 ≤ e^2) :
    a^2 + b^2 ≤ 17/18 * e^2 := by sorry

theorem groundEstimate (m C η A F e X Y : ℝ)
    (hc : 0 ≤ C) (hf : 0 ≤ F)
    (hX : (m-C*m^2)*A^2 ≤ X)
    (hY : -η*A*e ≤ Y)
    (hg : m*F ≤ 17/18*e^2) :
    (m-C*m^2-18*η^2)*(A^2+F) ≤ X + 2*Y + e^2 := by sorry

theorem operatorStep {I : Type} [Fintype I]
    (Q : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (ρ : ℝ)
    (hρ : 0 < ρ) (hs : ∀ f g, pair f (Q g) = pair g (Q f))
    (hq : bounded Q ρ) (f : I → ℝ) :
    pair (Q f) (Q f) ≤ ρ^2 * pair f f := by sorry

theorem operatorPowers {I : Type} [Fintype I]
    (Q : (I → ℝ) →ₗ[ℝ] (I → ℝ)) (ρ : ℝ)
    (hρ : 0 < ρ) (hs : ∀ f g, pair f (Q g) = pair g (Q f))
    (hq : bounded Q ρ) (f : I → ℝ) (L : ℕ) :
    pair f (Q^[L] f) ≤ ρ^L * pair f f := by sorry

theorem survival {I : Type} [Fintype I] (Z : I → ℝ)
    (u : Finset I) (hu : ∀ i ∈ u, Z i = 0)
    (r b : ℝ) (hr : 0 < r) (h₁ : ∑ i, Z i = Fintype.card I * r)
    (h₂ : ∑ i, (Z i)^2 ≤ (1+b) * Fintype.card I * r^2) :
    (u.card : ℝ) ≤ b * Fintype.card I := by sorry

end MeshWalkChallenge
