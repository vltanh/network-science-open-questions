module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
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

namespace SelectiveTrace

/-- Coefficient of the shift by i in the pth forward difference at q. -/
def weight (q : ℝ) (p : ℕ) (i : Fin (p+1)) : ℝ :=
  p.choose i.val * (-q)^(p-i.val)

/-- Weighted sum of the matrices at the sampled lengths. -/
def mix {V J : Type} [Fintype J] (w : J → ℝ) (A : J → Matrix V V ℝ) :=
  ∑ i, w i • A i

/-- Product in the specified order, with repetitions allowed. -/
def blocks {V J : Type} [Fintype V] [DecidableEq V]
    (A : J → Matrix V V ℝ) {m : ℕ} (h : Fin m → J) :=
  (List.ofFn fun j => A (h j)).prod

/-- Apply the weight separately at each marked block. -/
def shifted {J : Type} [Fintype J] (w : J → ℝ) {m : ℕ}
    (F : (Fin m → J) → ℝ) : ℝ :=
  ∑ h, (∏ j, w (h j)) * F h

/-- Cardinality of a set of paths as a real coefficient. -/
def mass {X : Type} [Fintype X] (P : X → Prop) : ℝ :=
  (univ.filter P).card

/-- The two characteristic powers in the nonbacktracking recurrence. -/
def wave (a b : ℝ) (k : ℕ) : ℝ :=
  ((a^2-1)*a^k - (b^2-1)*b^k)/(a-b)

end SelectiveTrace
