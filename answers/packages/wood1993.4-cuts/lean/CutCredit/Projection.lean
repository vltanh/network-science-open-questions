module

public import CutCredit.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutCredit

variable {V : Type}

private theorem small (o : Bool) (x y s t : ℝ) (hs : box s) (ht : box t)
    (hx : s ≤ x) (hy : 1 - y ≤ t) (ho : o = true → s ≤ t) :
    jump o x y ≤ t - s := by
  have a := le_min hs.2 hx
  have b : 1 - t ≤ min 1 y := le_min (by linarith [ht.1]) (by linarith)
  have h : 1 - min 1 y - min 1 x ≤ t - s := by linarith
  cases o
  · exact h
  · exact max_le (sub_nonneg.mpr (ho rfl)) h

private theorem realizes (o : Bool) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let s := min 1 x
    let t := jump o x y + s
    box s ∧ box t ∧ s ≤ x ∧ 1 - y ≤ t ∧ (o = true → s ≤ t) := by
  have a : (0:ℝ) ≤ min 1 x := le_min zero_le_one hx
  have b : (0:ℝ) ≤ min 1 y := le_min zero_le_one hy
  have c := min_le_left (1:ℝ) x
  have d := min_le_left (1:ℝ) y
  have e := min_le_right (1:ℝ) x
  have f := min_le_right (1:ℝ) y
  cases o
  · simp only [box, jump, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨a, c⟩, ⟨by linarith, by linarith⟩, e, by linarith, by simp⟩
  · have g : max 0 (1 - min 1 y - min 1 x) ≤ 1 - min 1 x :=
      max_le (by linarith) (by linarith)
    have h := le_max_left (0:ℝ) (1 - min 1 y - min 1 x)
    have i := le_max_right (0:ℝ) (1 - min 1 y - min 1 x)
    simp only [box, jump, ↓reduceIte, true_implies]
    exact ⟨⟨a,c⟩, ⟨by linarith, by linarith⟩, e, by linarith, by linarith⟩

/-- Exact elimination of the cut indicators with and without their order constraint. See `thm:projection`. -/
theorem project (C : Type) (ord : Bool) (F : Finset C) (X Y L W : C → ℝ) (B R : ℝ)
    (hn : ∀ c ∈ F, 0 ≤ X c ∧ 0 ≤ Y c ∧ 0 ≤ W c) :
    rows ord F X Y L W B R ↔
    (∀ c ∈ F, jump ord (X c) (Y c) ≤ L c) ∧
    B + ∑ c ∈ F, W c * jump ord (X c) (Y c) ≤ R := by
  constructor
  · rintro ⟨s,t,h,b⟩
    have key (c) (hc : c ∈ F) : jump ord (X c) (Y c) ≤ t c - s c := by
      obtain ⟨u,v,x,y,o,_⟩ := h c hc
      exact small ord _ _ _ _ u v x y o
    refine ⟨fun c hc => (key c hc).trans (h c hc).2.2.2.2.2, le_trans ?_ b⟩
    exact add_le_add_right (sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_left (key c hc) (hn c hc).2.2) _
  · rintro ⟨l,b⟩
    refine ⟨fun c => min 1 (X c), fun c => jump ord (X c) (Y c) + min 1 (X c), ?_, ?_⟩
    · intro c hc
      obtain ⟨x,y,_⟩ := hn c hc
      obtain ⟨u,v,h,k,o⟩ := realizes ord _ _ x y
      exact ⟨u,v,h,k,o,by simpa using l c hc⟩
    · simpa using b

/-- Ordering the indicators retains the original budget and implies the printed rows. See `thm:dominance`. -/
theorem dominance (C : Type) (F : Finset C) (X Y L W : C → ℝ) (B R : ℝ)
    (hw : ∀ c ∈ F, 0 ≤ W c) (h : rows true F X Y L W B R) :
    B ≤ R ∧ rows false F X Y L W B R := by
  obtain ⟨s,t,d,hb⟩ := h
  have k : 0 ≤ ∑ c ∈ F, W c * (t c - s c) := by
    exact sum_nonneg fun c hc => mul_nonneg (hw c hc)
      (sub_nonneg.mpr ((d c hc).2.2.2.2.1 rfl))
  refine ⟨by linarith, s,t,?_,hb⟩
  intro c hc
  obtain ⟨u,v,x,y,_,l⟩ := d c hc
  exact ⟨u,v,x,y,by simp,l⟩

/-- The original LP pays for each branch that is not fully broken. See `lem:paths`. -/
theorem pathBound (V : Type) [Fintype V] (a b b' g g' : V → ℝ)
    (h : legs a b b' g g') (hb : 2 * cost g g' ≤ 3) :
    (Fintype.card V : ℝ) - 3/2 ≤ cost b b' := by
  have hsum : ∑ _ : V, (1:ℝ) ≤ ∑ i, ((b i + b' i) + (g i + g' i)) := by
    apply sum_le_sum
    intro i _
    obtain ⟨_,_,_,_,_,x,y⟩ := h i
    linarith
  rw [sum_add_distrib] at hsum
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at hsum
  unfold cost at *
  linarith

/-- A binary solution obtains a unit credit on the opposite cut. See `thm:diamond`. -/
theorem diamond :
    let a : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let z : Fin 2 → ℝ := fun _ => 0
    let g' := fun i => 1 - a i
    legs a z z a g' ∧ cost z z = 0 ∧ 2 * cost a g' = 4 ∧
    rows false {{0}} (left a) (right a) (fun _ => 0) (fun _ => 1) (2 * cost a g') 3 := by
  dsimp only
  refine ⟨?_, by simp [cost], by norm_num [cost], ?_⟩
  · intro i
    fin_cases i <;> norm_num [box]
  · refine ⟨fun _ => 1, fun _ => 0, ?_, ?_⟩
    · intro c hc
      have e : c = {0} := by simpa using hc
      subst c
      norm_num [box, left, right, Finset.compl_singleton, Fin.univ_succ]
    · norm_num [cost]

end CutCredit
