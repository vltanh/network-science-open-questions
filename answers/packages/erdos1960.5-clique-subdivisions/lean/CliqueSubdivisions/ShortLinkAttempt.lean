module

public import CliqueSubdivisions.ShortLinkSlope

@[expose] public section

namespace CliqueSubdivisions.Short

open Finset Arms
open scoped BigOperators Classical

noncomputable section

variable {I Ω : Type} [DecidableEq I] {P : Ω → I → I} {H : Finset Ω}
  {τ : I → I} {Z Y C R X : Finset I} {N b a J : ℕ} {i : I}

def missed (M τ : I → I) (Z Y : Finset I) (t : ℕ) (i : I) : Prop :=
  ∀ j ∈ Y, ¬ Link M τ Z i j (t+1)

def failed (M τ : I → I) (Z X Y : Finset I) (J : ℕ) : Prop :=
  ∀ i ∈ X, missed M τ Z Y J i

def cost (N b J a : ℕ) := Real.exp (-(a:ℝ) * J * (b / (8*N:ℝ)))

def Claim (P : Ω → I → I) (τ : I → I) (Z Y : Finset I) (N b J a : ℕ) : Prop :=
  ∀ {H : Finset Ω} {R C X : Finset I}, Law P H R → Pool τ Z Y C R X N J →
    2*a ≤ X.card → mass H (fun ω => failed (P ω) τ Z X Y J) ≤ H.card * cost N b J a

lemma remains {X : Finset I} (h : 2*a+1 ≤ X.card) (j : I) : 2*a ≤ (X.erase j).card := by
  by_cases hj : j ∈ X
  · have := card_erase_add_one hj
    omega
  rw [erase_eq_of_notMem hj]
  omega

lemma attempt (ih : Claim P τ Z Y N b J a) (hb : 0 < b) (hy : b ≤ Y.card)
    (hn : 0 < N) (t : ℕ) (ht : t ≤ J) (hl : Law P H R)
    (h : Pool τ Z Y C R X N J) (hx : 2*a+1 ≤ X.card) (hi : Current i Y C R X) :
    mass H (fun ω => failed (P ω) τ Z X Y J ∧ missed (P ω) τ Z Y t i) ≤
      H.card * ((1 - t * ((b:ℝ) / (8*N))) * cost N b J a) := by
  induction t generalizing H R C X i with
  | zero =>
    rw [Nat.cast_zero,zero_mul,sub_zero,one_mul]
    exact (mass_mono (fun _ _ hh => hh.1)).trans (ih hl h (by omega))
  | succ t iht =>
    have hs : 0 < (R.erase i).card :=
      hb.trans_le (hy.trans (card_le_card (h.target_remaining hi)))
    let u := (b:ℝ)/(8*N)
    push_cast
    refine hl.bound hi.present hs _ (fun j => allowance Y C u t j * cost N b J a) ?_ ?_
    · intro j hj
      by_cases hjy : j ∈ Y
      · have hjc : j ∉ C := fun he => disjoint_left.mp h.yz hjy (h.clean he)
        rw [show allowance Y C u t j = 0 by simp [allowance,hjy,hjc],zero_mul,mul_zero]
        apply le_of_eq
        apply mass_zero
        intro ω hω he
        exact he.2 j hjy (Link.direct (child_iff.mp hω).2)
      by_cases hjc : j ∈ C
      · obtain ⟨h',hi'⟩ := h.advance hi hjc
        have h₁ := iht (by omega) (hl.child_law hi.present hj) h' hx hi'
        rw [show allowance Y C u t j = 1-t*u by simp [allowance,hjy,hjc]]
        refine (mass_mono ?_).trans h₁
        intro ω hω he
        refine ⟨he.1,?_⟩
        intro k hk hlink
        have hm := (child_iff.mp hω).2
        exact he.2 k hk (Link.step (by rw [hm]; exact h.clean hjc) (by rw [hm]; exact hlink))
      have h₁ := ih (hl.child_law hi.present hj) (h.stop hi hj hjy hjc) (remains hx j)
      rw [show allowance Y C u t j = 1 by simp [allowance,hjy,hjc],one_mul]
      exact (mass_mono fun _ _ he k hk => he.1 k (mem_erase.mp hk).2).trans h₁
    rw [← sum_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.allowance_bound hi ht hn hy) (Real.exp_pos _).le

lemma cost_next (N b J a : ℕ) :
    (1 - J * ((b:ℝ)/(8*N))) * cost N b J a ≤ cost N b J (a+1) := by
  refine (mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg _) (Real.exp_pos _).le).trans_eq ?_
  unfold cost
  rw [← Real.exp_add]
  push_cast
  congr 1
  ring

lemma iterate (P : Ω → I → I) (τ : I → I) (Z Y : Finset I) (N b J : ℕ)
    (hb : 0 < b) (hy : b ≤ Y.card) (hn : 0 < N) (a : ℕ) :
    Claim P τ Z Y N b J a := by
  induction a with
  | zero =>
    intro H R C X _ _ _
    rw [show cost N b J 0 = 1 by simp [cost],mul_one]
    exact mass_le _ _
  | succ a ih =>
    intro H R C X hl h hx
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < X.card by omega)
    obtain ⟨h',hi'⟩ := h.take hi
    have hh := attempt ih hb hy hn J le_rfl hl h'
      (by have := card_erase_add_one hi; omega) hi'
    exact (mass_mono (fun _ _ he => ⟨fun k hk => he k (mem_erase.mp hk).2,he i hi⟩)).trans
      (hh.trans (mul_le_mul_of_nonneg_left (cost_next N b J a) (Nat.cast_nonneg _)))

end

end CliqueSubdivisions.Short
