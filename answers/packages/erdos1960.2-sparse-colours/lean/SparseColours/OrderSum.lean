module

public import SparseColours.Continuation

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {E : Type} {F G : Multiset E → ℝ}

def partialSum (F : Multiset E → ℝ) : ℕ → Multiset E → ℝ
  | 0, _ => 0
  | k+1, x => F x + mark (fun y _ => partialSum F k y) x / (k+1:ℝ)

/-- Mean sum of F over the nonempty prefixes in uniform order. -/
def orderSum (F : Multiset E → ℝ) (x : Multiset E) := partialSum F x.card x

@[simp] lemma orderSum_zero (F : Multiset E → ℝ) : orderSum F 0 = 0 := rfl

lemma orderSum_eq (F : Multiset E → ℝ) (x : Multiset E) :
    (x.card:ℝ) * orderSum F x =
      (x.card:ℝ) * F x + mark (fun y _ => orderSum F y) x := by
  cases x using Multiset.induction_on with
  | empty => simp
  | cons a x =>
    have hm : mark (fun y _ => orderSum F y) (a ::ₘ x) =
        mark (fun y _ => partialSum F x.card y) (a ::ₘ x) := by
      refine mark_congr _ ?_
      intro y e h
      have hc := congrArg Multiset.card h
      simp only [Multiset.card_cons,Nat.add_right_cancel_iff] at hc
      simp only [orderSum,hc]
    rw [hm,Multiset.card_cons,Nat.cast_succ]
    conv_lhs => rw [orderSum,Multiset.card_cons,partialSum]
    field_simp

lemma orderSum_congr {x : Multiset E} (h : ∀ y ≤ x, F y = G y) :
    orderSum F x = orderSum G x := by
  suffices ∀ k y, y ≤ x → partialSum F k y = partialSum G k y from this _ _ le_rfl
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro y hy
    rw [partialSum,partialSum,h y hy]
    congr 2
    refine mark_congr _ fun z e he => ih z ?_
    exact (Multiset.le_cons_self z e).trans (he.symm ▸ hy)

lemma orderSum_inc (hf : Monotone F) (h0 : ∀ x, 0 ≤ F x) (x : Multiset E) (a : E) :
    orderSum F x ≤ orderSum F (a ::ₘ x) := by
  induction x using Multiset.strongInductionOn with
  | ih y ih =>
    have ht : mark (fun z _ => orderSum F z) y ≤ mark (fun z _ => orderSum F (a ::ₘ z)) y := by
      refine mark_le _ fun z e he => ih z ?_
      rw [← he]
      exact Multiset.lt_cons_self _ _
    have h₁ := mul_le_mul_of_nonneg_left (hf (Multiset.le_cons_self y a))
      (Nat.cast_nonneg (α:=ℝ) y.card)
    apply le_of_mul_le_mul_left _ (show 0 < ((a ::ₘ y).card:ℝ) by simp; positivity)
    rw [orderSum_eq F (a ::ₘ y),mark_cons,Multiset.card_cons,Nat.cast_succ]
    linarith only [h₁,h0 (a ::ₘ y),ht,orderSum_eq F y]

lemma orderSum_mono (hf : Monotone F) (h0 : ∀ x, 0 ≤ F x) :
    Monotone (orderSum F) := by
  intro x y h
  obtain ⟨z,rfl⟩ := Multiset.le_iff_exists_add.mp h
  clear h
  induction z using Multiset.induction_on with
  | empty => simp
  | cons a z ih =>
    rw [Multiset.add_cons]
    exact ih.trans (orderSum_inc hf h0 _ _)

lemma orderSum_gain (F : Multiset E → ℝ) (x : Multiset E) :
    mark (fun y e => orderSum F (e ::ₘ y) - orderSum F y) x = x.card * F x := by
  rw [mark_sub,mark_full,orderSum_eq,add_sub_cancel_right]

variable [Fintype E]

lemma orderSum_step (F g : Multiset E → ℝ) (m : ℕ) :
    draws (fun x => g x * orderSum F x) (m+1) 0 =
    draws (fun x => g x * F x) (m+1) 0 +
      draws (fun x => (avg fun e => g (e ::ₘ x)) * orderSum F x) m 0 := by
  rw [← sub_eq_iff_eq_add',← draws_sub]
  simp only [← avg_mul]
  apply draws_erase
  intro x
  rw [mul_sub,← mul_assoc, mul_right_comm (x.card:ℝ),orderSum_eq,mul_comm _ (g x),mul_add]
  have hh := mark_mul (g x) (fun y _ => orderSum F y) x
  rw [← hh]
  simp only [mul_left_comm (x.card:ℝ) (g x),add_sub_cancel_left]
  exact mark_congr _ fun _ _ he => by rw [he]

end SparseColours.Occ
