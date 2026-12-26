module

public import NetAccuracy.Collision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Count a branching vertex only if it is encountered before the first
repeat of the random mapping chain. -/

public section

namespace NetAccuracy

open Finset
open scoped BigOperators

variable {n m : ℕ}

private lemma chain (d : Fin (n+1) → ℕ) (w : Tape n m)
    (h : ∀ i : Fin (n+1), visits (large n) w i.val = i.val → d i ≤ 1)
    (t : ℕ) (j : Fin (n+1)) (hj : j.val < reached d (visits (large n) w) t) :
    visits (large n) w j.val = j.val := by
  induction t generalizing j with
  | zero =>
    rw [reached] at hj
    rw [show j.val = 0 by omega, visits]
  | succ t ih =>
    let r := reached d (visits (large n) w) t
    by_cases he : j.val < r
    · exact ih j he
    have hr : r ≤ n+1 := by omega
    have hb : budget d r ≤ r := by
      have hh := prefix_card hr
      rw [card_filter] at hh
      apply le_trans _ hh.le
      apply sum_le_sum
      intro i _
      split
      · rename_i hi
        exact h i (ih i hi)
      · exact le_rfl
    change j.val < 1 + visits (large n) w (budget d r) at hj
    have ht := visits_time (large n) w (budget d r)
    rw [show j.val = budget d r by omega]
    omega

private noncomputable def flag (d : Fin (n+1) → ℕ) (i : Fin (n+1)) : ℝ :=
  if 1 < d i then 1 else 0

private lemma fresh_nonneg (x : ℕ → ℕ) (j : ℕ) : 0 ≤ fresh x j := by
  unfold fresh
  split <;> simp

private lemma path_bound (d : Fin (n+1) → ℕ) (w : Tape n m) (t : ℕ) :
    (reached d (visits (large n) w) t : ℝ) ≤
    ∑ i : Fin (n+1), (fresh (visits (large n) w) i.val +
      ((n : ℝ)+1) * (flag d i * fresh (visits (large n) w) i.val)) := by
  let x := visits (large n) w
  have hr : reached d x t ≤ n+1 := by
    cases t with
    | zero => rw [reached]; omega
    | succ k =>
      rw [reached, Nat.add_comm]
      exact Nat.add_le_add_right (visits_le w (by simp [large]) _) _
  have hf (i : Fin (n+1)) : 0 ≤ flag d i := by unfold flag; split <;> simp
  by_cases h : ∀ i : Fin (n+1), x i.val = i.val → d i ≤ 1
  · have he := congrArg (Nat.cast : ℕ → ℝ) (prefix_card hr)
    rw [card_filter] at he
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at he
    apply he.ge.trans
    apply sum_le_sum
    intro i _
    have hp : 0 ≤ ((n : ℝ)+1) * (flag d i * fresh x i.val) :=
      mul_nonneg (by positivity) (mul_nonneg (hf i) (fresh_nonneg x _))
    apply le_trans _ (le_add_of_nonneg_right hp)
    split
    · rename_i hi
      simp [fresh, chain d w h _ _ hi]
    · exact fresh_nonneg _ _
  push Not at h
  obtain ⟨i, hi, hd⟩ := h
  apply le_trans _ (single_le_sum _ (mem_univ i))
  · have h' := Nat.cast_le (α := ℝ) |>.mpr hr
    rw [Nat.cast_add, Nat.cast_one] at h'
    have hx : fresh x i.val = 1 := by simp [fresh, hi]
    dsimp only [x] at hx
    rw [hx, show flag d i = 1 by simp [flag, hd], one_mul, mul_one]
    exact h'.trans (le_add_of_nonneg_left zero_le_one)
  intro j _
  exact add_nonneg (fresh_nonneg x _) (mul_nonneg (by positivity)
    (mul_nonneg (hf j) (fresh_nonneg x _)))

private lemma uniform_flag (d : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    ((n : ℝ)+1) * (𝔼 σ : Equiv.Perm (Fin (n+1)), flag (d ∘ σ) i) = hubs d := by
  have he (j : Fin (n+1)) :
      (𝔼 σ : Equiv.Perm (Fin (n+1)), flag (d ∘ σ) i) =
      𝔼 σ : Equiv.Perm (Fin (n+1)), flag (d ∘ σ) j := by
    apply Fintype.expect_equiv (Equiv.mulRight (Equiv.swap i j))
    intro σ
    simp [flag]
  have hs (σ : Equiv.Perm (Fin (n+1))) :
      (∑ j, flag (d ∘ σ) j) = (hubs d : ℝ) := by
    change (∑ j, flag d (σ j)) = _
    rw [Equiv.sum_comp]
    unfold flag hubs
    rw [card_filter]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hg := sum_congr (s₁ := univ) rfl (fun j _ => he j)
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
    ← expect_sum_comm] at hg
  simpa only [hs, Fintype.expect_const] using hg

private lemma first_hub (d : Fin (n+1) → ℕ) (w : Tape n m) (t : ℕ) :
    (𝔼 σ : Equiv.Perm (Fin (n+1)), (reached (d ∘ σ) (visits (large n) w) t : ℝ)) ≤
    ((hubs d : ℝ)+1) * ∑ i : Fin (n+1), fresh (visits (large n) w) i.val := by
  have h := expect_le_expect (s := univ) (fun (σ : Equiv.Perm (Fin (n+1))) _ => path_bound (d ∘ σ) w t)
  refine h.trans ?_
  rw [expect_sum_comm, mul_sum]
  apply sum_le_sum
  intro i _
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, ← expect_mul, ← mul_assoc,
    uniform_flag, add_mul, one_mul, add_comm]

variable [NeZero n]

/-- Even an unrestricted outdegree at a hub gives little expected reach
when the number of hubs is small compared with the square root of population. -/
theorem birthday (d : Fin (n+1) → ℕ) (t : ℕ) :
    mean d t ^ 2 ≤ 2 * ((n : ℝ)+1) * ((hubs d : ℝ)+1)^2 := by
  have h : mean d t ≤ ((hubs d : ℝ)+1) *
      (∑ i : Fin (n+1), clean n (∑ j, d j) i.val) := by
    unfold mean expected clean
    rw [expect_comm, ← expect_sum_comm, mul_expect]
    exact expect_le_expect fun w _ => first_hub d w t
  have hp : 0 ≤ mean d t :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => Nat.cast_nonneg _
  refine (pow_le_pow_left₀ hp h 2).trans ?_
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (chain_bound _) (sq_nonneg _)

end NetAccuracy
