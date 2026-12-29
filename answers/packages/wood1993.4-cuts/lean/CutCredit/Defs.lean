module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases

@[expose] public section
open Finset
open scoped Classical
noncomputable section

-- BEGIN SHARED DEFINITIONS
namespace CutCredit

variable {V C E : Type}

def box (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1

def jump (ord : Bool) (x y : ℝ) : ℝ :=
  let d := 1 - min 1 y - min 1 x
  if ord then max 0 d else d

def rows (ord : Bool) (F : Finset C) (X Y L W : C → ℝ) (B R : ℝ) : Prop :=
  ∃ s t : C → ℝ,
    (∀ c ∈ F, box (s c) ∧ box (t c) ∧ s c ≤ X c ∧ 1 - Y c ≤ t c ∧
      (ord = true → s c ≤ t c) ∧ t c - s c ≤ L c) ∧
    B + ∑ c ∈ F, W c * (t c - s c) ≤ R

def left (a : V → ℝ) (S : Finset V) := ∑ i ∈ S, a i

def right [Fintype V] (a : V → ℝ) (S : Finset V) := ∑ i ∈ Sᶜ, (1 - a i)

def rebate [Fintype V] (a : V → ℝ) (S : Finset V) :=
  max 0 (-jump false (left a S) (right a S))

def legs (a b b' g g' : V → ℝ) : Prop :=
  ∀ i, box (a i) ∧ box (b i) ∧ box (b' i) ∧ box (g i) ∧ box (g' i) ∧
    a i ≤ b i + g i ∧ 1 - a i ≤ b' i + g' i

def cost [Fintype V] (x y : V → ℝ) := ∑ i, (x i + y i)

def fork (a b b' b'' g g' g'' R : ℝ) : Prop :=
  box a ∧ box b ∧ box b' ∧ box b'' ∧ box g ∧ box g' ∧ box g'' ∧
  1 ≤ b + g ∧ a ≤ b' + g' ∧ 1 - a ≤ b'' + g'' ∧ g + R*(g' + g'') ≤ R

def crosses (x y : E → ℝ) (t : ℝ) (e : E) : Prop := x e < t ∧ t ≤ y e

def spent [Fintype E] (r : E → ℕ) (A : Finset E) := ∑ e ∈ A, r e

def residual [Fintype E] (x y u : E → ℝ) (t : ℝ) (A : Finset E) :=
  ∑ e, if crosses x y t e ∧ e ∉ A then u e else 0

end CutCredit
-- END SHARED DEFINITIONS
