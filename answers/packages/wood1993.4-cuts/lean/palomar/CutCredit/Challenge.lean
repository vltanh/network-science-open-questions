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

open CutCredit
open scoped Classical

namespace CutCreditChallenge

theorem project (C : Type) (ord : Bool) (F : Finset C) (X Y L W : C → ℝ) (B R : ℝ)
    (hn : ∀ c ∈ F, 0 ≤ X c ∧ 0 ≤ Y c ∧ 0 ≤ W c) :
    rows ord F X Y L W B R ↔
    (∀ c ∈ F, jump ord (X c) (Y c) ≤ L c) ∧
    B + ∑ c ∈ F, W c * jump ord (X c) (Y c) ≤ R := by sorry

theorem dominance (C : Type) (F : Finset C) (X Y L W : C → ℝ) (B R : ℝ)
    (hw : ∀ c ∈ F, 0 ≤ W c) (h : rows true F X Y L W B R) :
    B ≤ R ∧ rows false F X Y L W B R := by sorry

theorem pathBound (V : Type) [Fintype V] (a b b' g g' : V → ℝ)
    (h : legs a b b' g g') (hb : 2 * cost g g' ≤ 3) :
    (Fintype.card V : ℝ) - 3/2 ≤ cost b b' := by sorry

theorem diamond :
    let a : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let z : Fin 2 → ℝ := fun _ => 0
    let g' := fun i => 1 - a i
    legs a z z a g' ∧ cost z z = 0 ∧ 2 * cost a g' = 4 ∧
    rows false {{0}} (left a) (right a) (fun _ => 0) (fun _ => 1) (2 * cost a g') 3 := by sorry

theorem ceiling (V : Type) [Fintype V] (hm : 3 ≤ Fintype.card V)
    (a : V → ℝ) (ha : ∀ i, box (a i)) (F : Finset (Finset V)) :
    ∑ S ∈ F, rebate a S ≤ (2:ℝ)^Fintype.card V - Fintype.card V - 2 := by sorry

theorem midpoint (V : Type) [Fintype V] (hm : 3 ≤ Fintype.card V) :
    let a : V → ℝ := fun _ => 1/2
    (∀ S, jump false (left a S) (right a S) ≤ 0) ∧
    ∑ S, rebate a S = (2:ℝ)^Fintype.card V - Fintype.card V - 2 := by sorry

theorem collapse (V : Type) [Fintype V] (hm : 3 ≤ Fintype.card V) :
    let a : V → ℝ := fun _ => 1/2
    let z : V → ℝ := fun _ => 0
    legs a z z a a ∧ cost z z = 0 ∧
    rows false univ (left a) (right a) (fun _ => 0) (fun _ => 1) (2 * cost a a) 3 := by sorry

theorem triangle (R : ℝ) (hr : 1 ≤ R) :
    (∀ a b x y g p q, fork a b x y g p q R → 1 ≤ R * (2*b+x+y)) ∧
    fork 1 0 (1/R) 0 1 (1-1/R) 0 R ∧ fork 1 0 1 0 1 0 0 R ∧
    (∀ a b x y : ℝ, 0 ≤ b → jump false a 0 ≤ y → jump false 0 (1-a) ≤ x →
      1 ≤ 2*b+x+y) := by sorry

theorem budget (E : Type) [Fintype E] (x y u b g : E → ℝ) (r : E → ℕ) (R : ℕ) (I : ℝ)
    (hi : 0 ≤ I) (he : ∀ e, box (x e) ∧ box (y e) ∧ 0 ≤ u e ∧
      0 ≤ b e ∧ 0 ≤ g e ∧ y e - x e ≤ b e + g e)
    (hb : ∑ e, (r e : ℝ) * g e ≤ R)
    (ho : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ A : Finset E, spent r A ≤ R → I ≤ residual x y u t A) :
    I ≤ ((R : ℝ) + 1) * ∑ e, u e * b e := by sorry

end CutCreditChallenge
