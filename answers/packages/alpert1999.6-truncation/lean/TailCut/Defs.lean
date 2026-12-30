module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace TailCut

/-- Total squared projections of class indicators onto mode i. -/
def mass {V K I : Type} [Fintype V] [Fintype K]
    (U : V → I → ℝ) (P : V → K) (i : I) : ℝ :=
  ∑ h : K, (∑ v : V, if P v = h then U v i else 0)^2

/-- Sum of all entries within classes, counting ordered pairs. -/
def traceCost {V K : Type} [Fintype V] (Q : V → V → ℝ) (P : V → K) : ℝ :=
  ∑ v : V, ∑ w : V, if P v = P w then Q v w else 0

/-- Kernel with specified eigenvalues and columns. -/
def spectral {V I : Type} [Fintype I] (U : V → I → ℝ) (l : I → ℝ) (v w : V) : ℝ :=
  ∑ i : I, l i * U v i * U w i

/-- Weighted sum over all modes. -/
def energy {I : Type} [Fintype I] (l z : I → ℝ) : ℝ := ∑ i, l i * z i

/-- Missing eigenvalues filled by a common value. -/
def filled {I : Type} (s : Finset I) (l : I → ℝ) (H : ℝ) : I → ℝ :=
  fun i => if i ∈ s then l i else H

/-- Truncated max-sum score. -/
def score {I : Type} (s : Finset I) (l z : I → ℝ) (H : ℝ) : ℝ :=
  ∑ i ∈ s, (H-l i)*z i

/-- Tail accounting for the tree with p leaves on the first hub.
The selected side omits the first hub. -/
structure Profile where
  second : Bool
  left : ℕ
  right : ℕ
  tail : ℕ
  breaks : ℕ

/-- Number of leaves on the first hub. -/
def large (q : ℕ) : ℕ := 400*q^3

/-- Necessary conditions for a balanced cut. The right leaves include
the start of the path and the tail excludes that starting leaf. -/
def feasible (q : ℕ) (s : Profile) : Prop :=
  s.left + s.right + s.tail + (if s.second then 1 else 0) = large q + 1 ∧
  s.left ≤ large q ∧ s.right ≤ q ∧ s.tail ≤ large q - q ∧
  (s.right = 0 → 0 < s.tail → 0 < s.breaks)

/-- Ordinary crossing edges, each charged once. -/
def cut (q : ℕ) (s : Profile) : ℕ :=
  s.left + s.breaks + (if s.second then 1 + (q-s.right) else s.right)

/-- Cost under the penultimate mode correction. -/
def treeScore (q : ℕ) (s : Profile) (B G e : ℝ) : ℝ :=
  cut q s + G*((if s.second then 1 else 0) - s.right*B + e)^2

/-- The tail and q+1 leaves of the first hub. -/
def trial (q : ℕ) : Profile := ⟨false,q+1,0,large q-q,1⟩

end TailCut
-- END SHARED DEFINITIONS
