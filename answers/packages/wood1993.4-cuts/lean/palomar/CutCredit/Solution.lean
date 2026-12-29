module

public import CutCredit.Bounds

public section
open Finset
open CutCredit
open scoped Classical

namespace CutCreditChallenge

theorem project (C : Type) (ord : Bool) (F : Finset C) (X Y L W : C → ℝ) (B R : ℝ)
    (hn : ∀ c ∈ F, 0 ≤ X c ∧ 0 ≤ Y c ∧ 0 ≤ W c) :
    rows ord F X Y L W B R ↔
    (∀ c ∈ F, jump ord (X c) (Y c) ≤ L c) ∧
    B + ∑ c ∈ F, W c * jump ord (X c) (Y c) ≤ R := by
  exact CutCredit.project C ord F X Y L W B R hn

theorem dominance (C : Type) (F : Finset C) (X Y L W : C → ℝ) (B R : ℝ)
    (hw : ∀ c ∈ F, 0 ≤ W c) (h : rows true F X Y L W B R) :
    B ≤ R ∧ rows false F X Y L W B R := by
  exact CutCredit.dominance C F X Y L W B R hw h

theorem pathBound (V : Type) [Fintype V] (a b b' g g' : V → ℝ)
    (h : legs a b b' g g') (hb : 2 * cost g g' ≤ 3) :
    (Fintype.card V : ℝ) - 3/2 ≤ cost b b' := by
  exact CutCredit.pathBound V a b b' g g' h hb

theorem diamond :
    let a : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let z : Fin 2 → ℝ := fun _ => 0
    let g' := fun i => 1 - a i
    legs a z z a g' ∧ cost z z = 0 ∧ 2 * cost a g' = 4 ∧
    rows false {{0}} (left a) (right a) (fun _ => 0) (fun _ => 1) (2 * cost a g') 3 := by
  exact CutCredit.diamond

theorem ceiling (V : Type) [Fintype V] (hm : 3 ≤ Fintype.card V)
    (a : V → ℝ) (ha : ∀ i, box (a i)) (F : Finset (Finset V)) :
    ∑ S ∈ F, rebate a S ≤ (2:ℝ)^Fintype.card V - Fintype.card V - 2 := by
  exact CutCredit.ceiling V hm a ha F

theorem midpoint (V : Type) [Fintype V] (hm : 3 ≤ Fintype.card V) :
    let a : V → ℝ := fun _ => 1/2
    (∀ S, jump false (left a S) (right a S) ≤ 0) ∧
    ∑ S, rebate a S = (2:ℝ)^Fintype.card V - Fintype.card V - 2 := by
  exact CutCredit.midpoint V hm

theorem collapse (V : Type) [Fintype V] (hm : 3 ≤ Fintype.card V) :
    let a : V → ℝ := fun _ => 1/2
    let z : V → ℝ := fun _ => 0
    legs a z z a a ∧ cost z z = 0 ∧
    rows false univ (left a) (right a) (fun _ => 0) (fun _ => 1) (2 * cost a a) 3 := by
  exact CutCredit.collapse V hm

theorem triangle (R : ℝ) (hr : 1 ≤ R) :
    (∀ a b x y g p q, fork a b x y g p q R → 1 ≤ R * (2*b+x+y)) ∧
    fork 1 0 (1/R) 0 1 (1-1/R) 0 R ∧ fork 1 0 1 0 1 0 0 R ∧
    (∀ a b x y : ℝ, 0 ≤ b → jump false a 0 ≤ y → jump false 0 (1-a) ≤ x →
      1 ≤ 2*b+x+y) := by
  exact CutCredit.triangle R hr

theorem budget (E : Type) [Fintype E] (x y u b g : E → ℝ) (r : E → ℕ) (R : ℕ) (I : ℝ)
    (hi : 0 ≤ I) (he : ∀ e, box (x e) ∧ box (y e) ∧ 0 ≤ u e ∧
      0 ≤ b e ∧ 0 ≤ g e ∧ y e - x e ≤ b e + g e)
    (hb : ∑ e, (r e : ℝ) * g e ≤ R)
    (ho : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ A : Finset E, spent r A ≤ R → I ≤ residual x y u t A) :
    I ≤ ((R : ℝ) + 1) * ∑ e, u e * b e := by
  exact CutCredit.budget E x y u b g r R I hi he hb ho

end CutCreditChallenge
