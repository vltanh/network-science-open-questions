module

public import TuranTriples.Ordered

@[expose] public section

namespace TuranTriples

open Finset

variable {V : Type} {w : Weights} {m : ℕ}

/-- Use red loops for counting. Only distinct vertices enter the family. -/
def paint [DecidableEq V] (f : V → Label w m) (x y : V) : Bool :=
  decide (x = y) || red (f x).1 (f y).1 ((f x).2.2 != (f y).2.2)

def spike (f : V → Label w m) (i : ℕ) (x : V) : ℤ := mark ((f x).1.val == i)

def bonusTriple (f : V → Label w m) (x y z : V) : ℤ :=
  mark (rainbow (f x).1 (f y).1 (f z).1)

theorem rainbow_count : ∀ i j k : Colour,
    mark (rainbow i j k) =
      mark (i.val == 0) * mark (j.val == 1) * mark (k.val == 2) +
      mark (i.val == 0) * mark (j.val == 2) * mark (k.val == 1) +
      mark (i.val == 1) * mark (j.val == 0) * mark (k.val == 2) +
      mark (i.val == 1) * mark (j.val == 2) * mark (k.val == 0) +
      mark (i.val == 2) * mark (j.val == 0) * mark (k.val == 1) +
      mark (i.val == 2) * mark (j.val == 1) * mark (k.val == 0) := by
  decide +kernel

theorem cube_bonus [Fintype V] (f : V → Label w m) :
    cube (bonusTriple f) =
    6 * (∑ x, spike f 0 x) * (∑ x, spike f 1 x) * (∑ x, spike f 2 x) := by
  have h : bonusTriple f = fun x y z =>
      spike f 0 x * spike f 1 y * spike f 2 z + spike f 0 x * spike f 2 y * spike f 1 z +
      spike f 1 x * spike f 0 y * spike f 2 z + spike f 1 x * spike f 2 y * spike f 0 z +
      spike f 2 x * spike f 0 y * spike f 1 z + spike f 2 x * spike f 1 y * spike f 0 z := by
    funext x y z
    exact rainbow_count _ _ _
  rw [h]
  simp only [cube_add, cube_triple]
  ring

variable [DecidableEq V] (f : V → Label w m)

theorem paint_flip (x y : V) : paint f x y = paint f y x := by
  unfold paint
  rw [row_sym, bne_comm]
  congr 1
  simp [eq_comm]

theorem paint_self (x : V) : paint f x x = true := by simp [paint]

def switch (x y z : V) : ℤ :=
  mark (paint f x y) * (1 - mark (paint f x z))

def diagonal (x y z : V) : ℤ :=
  if x = y then mark (paint f x z) else 0

def correction (x y z : V) : ℤ := if x = y then if y = z then 2 else 0 else 0

theorem rainbow_red : ∀ i j : Fin 3, ∀ p : Bool, red i j p := by decide +kernel

theorem switch_algebra : ∀ a b c u : Bool, (u → a && b && c) →
    mark (!u && (a == b) && (b == c)) =
      1 - mark a * (1 - mark c) - mark b * (1 - mark a) - mark c * (1 - mark b) - mark u := by
  decide +kernel

theorem goodman_point (hw : ∀ x, (f x).1.val < 11) (x y z : V) :
    ordered (fun x y z => core (f x) (f y) (f z)) x y z =
      1 - switch f x y z - switch f y z x - switch f z x y - bonusTriple f x y z -
      diagonal f x y z - diagonal f y z x - diagonal f z x y + correction x y z := by
  by_cases h₁ : x = y
  · subst y
    by_cases h : x = z
    · subst z
      simp [ordered,switch,bonusTriple,rainbow,paint_self,diagonal,correction,mark]
    simp only [ordered,ne_eq, not_true_eq_false, false_and, ↓reduceIte,
      switch,bonusTriple,rainbow,bne_self_eq_false,Bool.and_false,Bool.false_and,
      diagonal,correction,paint_self,paint_flip f z x,h,Ne.symm h]
    cases paint f x z <;> rfl
  by_cases h₂ : y = z
  · subst z
    simp [ordered,switch,bonusTriple,rainbow,diagonal,correction,paint_self,paint_flip f y x,h₁,
      Ne.symm h₁,mark]
    intro h
    rw [ite_eq_left h,sub_self]
  by_cases h₃ : x = z
  · subst z
    simp [ordered,switch,bonusTriple,rainbow,diagonal,correction,paint_self,paint_flip f y x,h₁,
      Ne.symm h₁,mark]
    intro h
    rw [ite_eq_left h,sub_self]
  have hd : (f x).1.val < 11 ∧ (f y).1.val < 11 ∧ (f z).1.val < 11 := ⟨hw x, hw y, hw z⟩
  simp only [ordered, ite_eq_left (show x ≠ y ∧ x ≠ z ∧ y ≠ z from ⟨h₁,h₃,h₂⟩),
    core,draw,pattern,ite_eq_left hd,switch,bonusTriple,diagonal,correction,ite_eq_right h₁,
    ite_eq_right h₂, ite_eq_right (Ne.symm h₃), sub_zero, add_zero, paint_flip f y x,
    paint_flip f z x,paint_flip f z y]
  simp only [paint,h₁,h₂,h₃, decide_false,Bool.false_or]
  apply switch_algebra
  intro hv
  have hh : (f x).1.val < 3 ∧ (f y).1.val < 3 ∧ (f z).1.val < 3 := by
    simp only [rainbow, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1.1.1
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨rainbow_red ⟨_,hh.1⟩ ⟨_,hh.2.1⟩ _, rainbow_red ⟨_,hh.2.1⟩ ⟨_,hh.2.2⟩ _⟩,
    rainbow_red ⟨_,hh.1⟩ ⟨_,hh.2.2⟩ _⟩


variable [Fintype V]

def degree (x : V) : ℤ := ∑ y, mark (paint f x y)

theorem cube_switch :
    cube (switch f) = ∑ x, degree f x * ((Fintype.card V : ℤ) - degree f x) := by
  simp only [cube,switch,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one, ← sum_mul,degree]

theorem cube_diagonal : cube (diagonal f) = ∑ x, degree f x := by
  unfold cube
  refine sum_congr rfl ?_
  intro x _
  rw [sum_comm]
  simp [diagonal,degree]

theorem cube_correction : cube (correction (V := V)) = (Fintype.card V : ℤ)*2 := by
  unfold cube
  simp [correction,sum_ite_irrel]

omit [DecidableEq V] in
theorem cube_rotate₂ (g : V → V → V → ℤ) :
    cube (fun x y z => g z x y) = cube g :=
  (cube_rotate (fun x y z => g y z x)).trans (cube_rotate g)

def cost (t e d : ℤ) : ℤ :=
  (d - t - 1) * (d - t - 1 + 1 - e)

def score (t e : ℤ) : ℤ :=
  2 * (∑ x, spike f 0 x) * (∑ x, spike f 1 x) * (∑ x, spike f 2 x) -
    ∑ x, cost t e (degree f x)

/-- Goodman's exact identity with the rainbow term subtracted. -/
theorem goodman (hw : ∀ x, (f x).1.val < 11)
    {t e : ℕ} (hv : Fintype.card V = 2*t + e) :
    cube (ordered (fun x y z => core (f x) (f y) (f z))) + 3 * score f t e =
      (2*(t : ℤ)+e) * ((2*(t : ℤ)+e)^2 + 2 - 3*((t : ℤ)+1)*(t+e)) := by
  rw [show ordered (fun x y z => core (f x) (f y) (f z)) = fun x y z =>
      1 - switch f x y z - switch f y z x - switch f z x y - bonusTriple f x y z -
      diagonal f x y z - diagonal f y z x - diagonal f z x y + correction x y z by
    funext x y z; exact goodman_point f hw x y z]
  simp only [cube_add,cube_sub]
  rw [cube_rotate (switch f),cube_rotate₂ (switch f),cube_rotate (diagonal f),
    cube_rotate₂ (diagonal f),cube_switch,cube_diagonal,cube_bonus,cube_correction]
  have h1 : cube (fun (_ _ _ : V) => (1:ℤ)) = (Fintype.card V : ℤ)^3 := by
    simp [cube]
    ring
  have h2 : (∑ x, cost t e (degree f x)) =
      (Fintype.card V : ℤ) * ((t:ℤ)+1) * (t+e) -
        (∑ x, degree f x * ((Fintype.card V : ℤ) - degree f x)) - (∑ x, degree f x) := by
    rw [mul_assoc]
    conv_rhs =>
      lhs; lhs
      rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro x _
    unfold cost
    rw [hv]
    push_cast
    ring
  rw [h1,score,h2,hv]
  push_cast
  ring


theorem score_bound (hw : ∀ i : Colour, i.val ≥ 11 → w i = 0)
    {t e : ℕ} (hv : Fintype.card V = 2*t+e)
    {k : ℤ} (hk : k ≤ score f t e) : Bonus t e k := by
  classical
  let h : Fin (2*t+e) ≃ V := (Fintype.equivFinOfCardEq hv).symm
  let φ := f ∘ h
  let H := sample core φ
  have hs : ∀ x, (f x).1.val < 11 := by
    intro x
    by_contra! h'
    have := (f x).2.1.isLt
    have := hw (f x).1 h'
    omega
  have hc : 6 * (#H : ℤ) = cube (ordered (fun x y z => core (f x) (f y) (f z))) := by
    rw [← ordered_card core_symm φ, ← cube_equiv h]
    simp only [cube,ordered,h.injective.ne_iff,φ,Function.comp_apply]
  refine ⟨H,fun _ hi => (mem_powersetCard.mp (mem_filter.mp hi).1).2,
    sample_covers (core_four hw) φ,?_⟩
  rw [hc, ← goodman f hs hv]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hk (by decide)) _

end TuranTriples
