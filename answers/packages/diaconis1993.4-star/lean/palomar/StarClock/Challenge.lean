module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace StarClock

variable {V : Type} [Fintype V] [DecidableEq V]

def Upper (k : ℕ) (β : ℝ) (f g : Finset V → ℝ) : Prop :=
  ∀ A : Finset V, A.card = k+1 →
    (k+1 : ℝ) * β * f A = ∑ i ∈ A, g (A.erase i)

def Lower (k l : ℕ) (D β : ℝ) (f g : Finset V → ℝ) : Prop :=
  ∀ B : Finset V, B.card = k →
    (D*β - (D-l)) * g B = ∑ i ∈ Bᶜ, f (insert i B)

def Mode (V : Type) [Fintype V] [DecidableEq V] (k l : ℕ) (D β : ℝ) : Prop :=
  ∃ f g : Finset V → ℝ, Upper k β f g ∧ Lower k l D β f g ∧
    ((∃ A : Finset V, A.card = k+1 ∧ f A ≠ 0) ∨
     (∃ B : Finset V, B.card = k ∧ g B ≠ 0))

def root (k l D : ℝ) :=
  (D-l+Real.sqrt ((D-l)^2 + 4*D*k*(l-1)/(k+1))) / (2*D)

def Second (V : Type) [Fintype V] [DecidableEq V] (k l : ℕ) (D b : ℝ) :=
  b < 1 ∧ Mode V k l D b ∧ ∀ β : ℝ, Mode V k l D β → β ≠ 1 → β ≤ b

end StarClock
-- END SHARED DEFINITIONS

open StarClock
open scoped Classical

namespace StarClockChallenge

theorem flat {V : Type} [Fintype V] [DecidableEq V] (k l : ℕ) (D β : ℝ)
    (f g : Finset V → ℝ) (hn : Fintype.card V = k+l)
    (hu : Upper k β f g) (hd : Lower k l D β f g)
    (h : (k:ℝ)*(l-1) < (k+1:ℝ)*β*(D*β-(D-l))) :
    ∀ A B : Finset V, A.card = k+1 → B.card = k+1 → f A = f B := by sorry

theorem exclude {V : Type} [Fintype V] [DecidableEq V] (k l : ℕ) (D β : ℝ)
    (hn : Fintype.card V = k+l) (hl : 0 < l) (hD : (l:ℝ) < D)
    (hp : 0 < β) (ht : 0 < D*β-(D-l))
    (h : (k:ℝ)*(l-1) < (k+1:ℝ)*β*(D*β-(D-l)))
    (hm : Mode V k l D β) : β = 1 := by sorry

theorem attain (V : Type) [Fintype V] [DecidableEq V] (k l : ℕ) (D β : ℝ)
    (hn : Fintype.card V = k+l) (hk : 0 < k) (hl : 0 < l)
    (hp : 0 < β) (he : (k+1:ℝ)*β*(D*β-(D-l)) = (k:ℝ)*(l-1)) :
    Mode V k l D β := by sorry

theorem rootFacts (k l D : ℝ) (hk : 0 < k) (hl : 1 ≤ l) (hD : l < D) :
    let b := root k l D
    0 < b ∧ 0 ≤ D*b-(D-l) ∧ b < 1 ∧
      (k+1)*b*(D*b-(D-l)) = k*(l-1) ∧
      (k+1)*(1-b)*(D+l-D*(1-b)) = k+l := by sorry

theorem exactSecond (V : Type) [Fintype V] [DecidableEq V] (k l : ℕ) (D : ℝ)
    (hn : Fintype.card V = k+l) (hk : 0 < k) (hl : 0 < l) (hD : (l:ℝ) < D) :
    Second V k l D (root k l D) := by sorry

theorem degreeGap (k l : ℝ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    let δ := 1-root k l (l+2*k)
    1/(2*(k+1)) < δ ∧ δ ≤ 1/(2*k+1) ∧ (δ = 1/(2*k+1) ↔ l = 1) := by sorry

theorem particleGap (k l : ℝ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    let δ := 1-root k l ((k+1)*(k+l))
    1/((k+1)*(k+2)) < δ ∧ δ ≤ 1/(k+1)^2 ∧ (δ = 1/(k+1)^2 ↔ l = 1) := by sorry

end StarClockChallenge
