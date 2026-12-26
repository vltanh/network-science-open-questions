module

public import NetAccuracy.Word
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Before a branching vertex, the exploration follows a random mapping chain.
A first-repeat bound applies even to an early end of the ticket sequence. -/

public section

namespace NetAccuracy

open Finset
open scoped BigOperators

variable {n m : ℕ}

lemma visits_time (g : ℕ → ℕ) (w : Tape n m) (j : ℕ) : visits g w j ≤ j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [visits]
    unfold step
    split_ifs <;> omega

/-- The first j draws hit different vertices outside the seed. -/
@[expose] noncomputable def fresh (x : ℕ → ℕ) (j : ℕ) : ℝ :=
  if x j = j then 1 else 0

/-- Probability of a repeat-free prefix, taken to be zero beyond the tape. -/
@[expose] noncomputable def clean (n m j : ℕ) : ℝ :=
  𝔼 w : Tape n m, fresh (visits (large n) w) j

lemma clean_nonneg (n m j : ℕ) : 0 ≤ clean n m j := by
  apply expect_nonneg
  intro w _
  unfold fresh
  split <;> simp

lemma clean_le_one [NeZero n] (m j : ℕ) : clean n m j ≤ 1 := by
  apply expect_le univ_nonempty
  intro w _
  unfold fresh
  split <;> simp

private lemma fresh_step (n j k : ℕ) (hj : j ≤ n) (hk : k ≤ j) :
    ((n : ℝ)+1) * (𝔼 u : Fin (n*(n+1)),
      if step (large n) k u.val = j+1 then (1 : ℝ) else 0) =
    ((n : ℝ)-j) * (if k = j then 1 else 0) := by
  by_cases h : k = j
  · subst k
    by_cases hn : n = 0
    · subst n
      simp [large, step, Nat.eq_zero_of_le_zero hj]
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hq : (n : ℝ)+1 ≠ 0 := by linarith
    have hg : large n j ≤ n*(n+1) := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ _)
    have he := step_sum (large n) j hg (fun k => if k = j+1 then (1 : ℝ) else 0)
    rw [Fintype.expect_eq_sum_div_card, he]
    simp only [Fintype.card_fin, large, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub hj, show ¬j=j+1 by omega, ↓reduceIte]
    field_simp
    ring
  have hs (u : Fin (n*(n+1))) : step (large n) k u.val ≠ j+1 := by
    unfold step
    split <;> omega
  simp [hs, h]

variable [NeZero n]

private lemma no_repeat (m j : ℕ) (hj : j ≤ n) (hm : j < m) :
  ((n : ℝ)+1) * clean n m (j+1) = ((n : ℝ)-j) * clean n m j := by
  have hl : LocalAt (j+1) (fun x => fresh x (j+1)) := by
    intro x y h
    simp only [fresh, h _ le_rfl]
  unfold clean
  rw [one_ticket (large n) hm hl, mul_expect, mul_expect]
  apply expect_congr rfl
  intro w _
  simp only [next, fresh, Function.update_self]
  exact fresh_step n j _ hj (visits_time _ _ _)

/-- A union bound for the chance of any repeat among the first j targets
and the seed. -/
lemma collision_bound (m j : ℕ) (hj : j ≤ n) (hm : j ≤ m) :
    1 - clean n m j ≤ (j : ℝ)*(j+1)/(2*((n : ℝ)+1)) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2*((n : ℝ)+1))]
  induction j with
  | zero => simp [clean, fresh, visits]
  | succ j ih =>
    have hr := no_repeat (n := n) m j (by omega) (by omega)
    have hu := mul_le_mul_of_nonneg_left (clean_le_one (n := n) m j)
      (by positivity : (0 : ℝ) ≤ (j : ℝ)+1)
    push_cast
    linarith [ih (by omega) (by omega)]

lemma collision_step (m j : ℕ) (hj : j ≤ n) :
    ((n : ℝ)+1) * clean n m (j+1) ≤ ((n : ℝ)-j) * clean n m j := by
  by_cases hm : j < m
  · exact (no_repeat m j hj hm).le
  have he : clean n m (j+1) = 0 := by
    apply expect_eq_zero
    intro w _
    have ht := visits_time (large n) w j
    unfold fresh
    rw [visits, dite_eq_right hm, ite_eq_right (by omega)]
  rw [he, mul_zero]
  exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj)) (clean_nonneg _ _ _)

lemma clean_weight (m : ℕ) :
    (∑ j : Fin (n+1), ((j.val : ℝ)+1) * clean n m j.val) ≤ (n : ℝ)+1 := by
  have h (j : Fin (n+1)) : ((j.val : ℝ)+1)*clean n m j.val ≤
      ((n : ℝ)+1)*clean n m j.val - ((n : ℝ)+1)*clean n m (j.val+1) := by
    linarith [collision_step (n := n) m j.val (by omega)]
  refine (sum_le_sum (fun j _ => h j)).trans ?_
  rw [Fin.sum_univ_eq_sum_range (f := fun j => ((n : ℝ)+1)*clean n m j -
    ((n : ℝ)+1)*clean n m (j+1))]
  rw [sum_range_sub' (fun j => ((n : ℝ)+1)*clean n m j)]
  have hp : 0 ≤ (n : ℝ)+1 := by positivity
  exact (sub_le_self _ (mul_nonneg hp (clean_nonneg _ _ _))).trans
    (mul_le_of_le_one_right hp (clean_le_one _ _))

/-- The square of the mean length before a repeat is at most twice the population. -/
lemma chain_bound (m : ℕ) :
    (∑ i : Fin (n+1), clean n m i.val)^2 ≤ 2 * ((n : ℝ)+1) := by
  let f := fun i : Fin (n+1) => clean n m i.val
  let g := fun (i j : Fin (n+1)) => if i.val < j.val + 1 then f j else 0
  have hg (j : Fin (n+1)) : (∑ i, g i j) = ((j.val : ℝ)+1)*f j := by
    unfold g
    rw [← sum_filter, sum_const, prefix_card (show j.val+1 ≤ n+1 by omega),
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have h (i j : Fin (n+1)) : f i * f j ≤ g i j + g j i := by
    have hi : 0 ≤ f i := clean_nonneg _ _ _
    have hj : 0 ≤ f j := clean_nonneg _ _ _
    have ha : f i * f j ≤ f i := mul_le_of_le_one_right hi (clean_le_one _ _)
    have hb : f i * f j ≤ f j := mul_le_of_le_one_left hj (clean_le_one _ _)
    unfold g
    split_ifs <;> first | omega | linarith
  have hw : (∑ j, ∑ i, g i j) ≤ (n : ℝ)+1 := by
    simp_rw [hg]
    exact clean_weight _
  change (∑ i, f i)^2 ≤ _
  rw [sq, sum_mul]
  simp_rw [mul_sum]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => h i j))).trans ?_
  simp_rw [sum_add_distrib]
  rw [sum_comm (f := g)]
  linarith

end NetAccuracy
