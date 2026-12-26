module

public import PositiveDiameter.Gap

public section

open Finset
open scoped Classical

namespace PositiveDiameter

variable {V : Type*} {G : V → V → Prop} {n : ℕ} {P : Profile V n}

private lemma diagonal (P : Profile V n) (hn : 2 ≤ n) (x : V) :
    jump (P.level x) (P.target x) = if P.root = x then P.diag else 0 := by
  by_cases h : x = P.terminal
  · subst x
    by_cases he : P.terminal = P.root
    · simp [jump, Profile.diag, he, P.initial, Profile.target,
        show 1 < n by omega]
    · rw [P.terminal_target, P.finalLevel he]
      simp [jump, Ne.symm he]
  · simp [jump, Profile.target, h, Profile.diag]
    intro he
    subst x
    exact Ne.symm h

private lemma unit_count (hn : 2 ≤ n) (hf : P.Fits G) (x y : V) :
    (if G x y then 1 else 0) + (if P.permits x y ∧ ¬ G x y then 1 else 0) +
      jump (P.level x) (P.target y) + (if x = y then 1 else 0) =
    1 + (if x = y then (if P.root = x then P.diag else 0) else 0) := by
  by_cases he : x = y
  · subst y
    have hh : ¬ G x x := fun h => (hf x x h).1 rfl
    rw [diagonal P hn]
    simp [hh, Profile.permits, Nat.add_comm]
  · by_cases ha : G x y
    · have ht := (hf x y ha).2
      simp [he, ha, jump, not_lt.mpr ht]
    · by_cases hu : P.target y ≤ P.level x + 1
      · simp [Profile.permits, jump, ha, he, hu, not_lt.mpr hu]
      · simp [Profile.permits, jump, ha, he, hu, lt_of_not_ge hu]

variable [Fintype V]

private lemma singleton_sum (x : V) (c : ℕ) :
    ∑ y, (if x = y then c else 0) = c := by
  rw [sum_eq_single x]
  · simp
  · intro y _ hy
    exact ite_eq_right (Ne.symm hy)
  · simp

private lemma square (m : ℕ) : m * (m - 1) + m = m * m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    ring

theorem accounting (hn : 2 ≤ n) (hf : P.Fits G) :
    size G + (P.holes G).card + n * (n - 1) / 2 +
      (n - 2) * P.extras.card + P.gaps.card =
      Fintype.card V * (Fintype.card V - 1) + P.diag := by
  have ht := sum_congr (s₁ := (univ : Finset V)) rfl fun x _ =>
    sum_congr (s₁ := (univ : Finset V)) rfl fun y _ => unit_count hn hf x y
  simp only [sum_add_distrib, singleton_sum, ← card_eq_sum_ones, card_univ] at ht
  rw [jumps P (by omega)] at ht
  have hsum : (∑ _ : V, Fintype.card V) = Fintype.card V * Fintype.card V := by
    simpa only [card_univ] using
      (sum_const_nat (s := (univ : Finset V)) (f := fun _ => Fintype.card V)
        (m := Fintype.card V) fun _ _ => rfl)
  have hprod : (univ : Finset (V × V)) = univ ×ˢ univ := by ext; simp
  unfold size Profile.holes
  rw [hprod, count_filter, count_filter]
  dsimp only
  have hs := square (Fintype.card V)
  omega

theorem deficit (hn : 3 ≤ n) (hm : n < Fintype.card V) (hf : P.Fits G) :
    upper (Fintype.card V) n =
      size G + (P.holes G).card + P.gaps.card + (n - 3) * P.diag := by
  have ho := order P (by omega)
  have ha := accounting (by omega) hf
  have he : P.extras.card = Fintype.card V - n - 1 + P.diag := by omega
  rw [he, Nat.mul_add, show n - 2 = (n - 3) + 1 by omega] at ha
  rw [Nat.add_mul _ _ P.diag, one_mul] at ha
  unfold upper
  rw [show n - 2 = (n - 3) + 1 by omega]
  omega

theorem maximum_bound (hn : 3 ≤ n) (hm : n < Fintype.card V) (hl : Loopless G)
    (h : Exact G n) : size G ≤ upper (Fintype.card V) n := by
  obtain ⟨P, hf⟩ := profile_exists (by omega) hl h
  rw [deficit hn hm hf]
  omega

theorem maximum_iff (hn : 3 ≤ n) (hm : n < Fintype.card V) (hf : P.Fits G) :
    size G = upper (Fintype.card V) n ↔
      P.holes G = ∅ ∧ P.gaps = ∅ ∧ (n = 3 ∨ P.terminal ≠ P.root) := by
  have he := deficit hn hm hf
  rw [← card_eq_zero, ← card_eq_zero]
  by_cases hd : P.terminal = P.root
  · simp only [Profile.diag, ite_eq_left hd, mul_one] at he
    simp only [hd, ne_eq, not_true_eq_false, or_false]
    omega
  · simp only [Profile.diag, ite_eq_right hd, mul_zero] at he
    rw [or_iff_right_of_imp (fun _ => hd), and_iff_left hd]
    omega

end PositiveDiameter
