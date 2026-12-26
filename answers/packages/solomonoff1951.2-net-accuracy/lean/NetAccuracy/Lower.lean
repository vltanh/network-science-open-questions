module

public import NetAccuracy.Scores
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive degrees allow an exploration to reach a long repeat-free
prefix. The score controls the probability of stopping beyond that prefix. -/

public section

namespace NetAccuracy

open Finset
open scoped BigOperators

variable {n m K R : ℕ} {δ a : ℝ}

private lemma size_bound (d : Fin (n+1) → ℕ) (w : Tape n m) (t : ℕ) :
    reached d (visits (large n) w) t ≤ n+1 := by
  cases t with
  | zero => rw [reached]; omega
  | succ k =>
    rw [reached, Nat.add_comm]
    exact Nat.add_le_add_right (visits_le w (by simp [large]) _) _

private lemma fixed (d : Fin (n+1) → ℕ) (w : Tape n m) :
    let L := reached d (visits (large n) w) (n+1)
    1 + visits (large n) w (budget d L) = L := by
  let r := reached d (visits (large n) w)
  have hr : Monotone r := reached_mono _ (visits_mono _ _)
  have h (j : ℕ) : r (j+1) = r j ∨ j+1 < r (j+1) := by
    induction j with
    | zero =>
      have he : r 0 = 1 := rfl
      have : r 0 ≤ r (0+1) := hr (Nat.le_succ 0)
      change r (0+1) = r 0 ∨ 0+1 < r (0+1)
      omega
    | succ j ih =>
      rcases ih with he | he
      · left
        change 1 + visits (large n) w (budget d (r (j+1))) =
          1 + visits (large n) w (budget d (r j))
        rw [he]
      have : r (j+1) ≤ r (j+1+1) := hr (Nat.le_succ (j+1))
      change r (j+1+1) = r (j+1) ∨ j+1+1 < r (j+1+1)
      omega
  exact (h (n+1)).resolve_right (fun h' => by
    have ht : r (n+1+1) ≤ n+1 := size_bound d w _
    omega)

private lemma positive_budget (d : Fin (n+1) → ℕ) (hd : ∀ i, 1 ≤ d i) {j : ℕ}
    (hj : j ≤ n+1) : j ≤ budget d j := by
  have he := prefix_card hj
  rw [card_filter] at he
  apply he.ge.trans
  apply sum_le_sum
  intro i _
  split
  · exact hd i
  · exact le_rfl

private lemma fresh_prefix (w : Tape n m) {j k : ℕ} (hj : j ≤ k)
    (h : visits (large n) w k = k) : visits (large n) w j = j := by
  induction k with
  | zero => simp [Nat.eq_zero_of_le_zero hj, visits]
  | succ k ih =>
    rcases hj.eq_or_lt with he | he
    · rwa [he]
    apply ih (by omega)
    have := visits_time (large n) w k
    rw [visits] at h
    unfold step at h
    split_ifs at h <;> omega

private lemma pointwise (d : Fin (n+1) → ℕ) (w : Tape n m) (hd : ∀ i, 1 ≤ d i)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hK : 2 ≤ K) (h : Margin n K R a δ) :
    (R : ℝ) * (fresh (visits (large n) w) (2*K) -
      score K R δ a d (visits (large n) w)) ≤
      reached d (visits (large n) w) (n+1) := by
  let x := visits (large n) w
  let L := reached d x (n+1)
  have hp : 0 ≤ score K R δ a d x := score_nonneg K R hδ d x
  have hn : (0 : ℝ) ≤ R := by positivity
  have hh : (0 : ℝ) ≤ L := by positivity
  change (R : ℝ) * (fresh x (2*K) - score K R δ a d x) ≤ L
  unfold fresh
  split
  · rename_i hf
    by_cases hr : R ≤ L
    · exact (mul_le_of_le_one_right hn (sub_le_self 1 hp)).trans (Nat.cast_le.mpr hr)
    have he : 1 + x (budget d L) = L := fixed d w
    have hL : 2*K ≤ L := by
      by_contra! hbad
      have ht : x L = L := fresh_prefix w hbad.le hf
      have ht' : x L ≤ x (budget d L) :=
        visits_mono _ _ (positive_budget d hd (size_bound d w _))
      omega
    have hx (j : ℕ) (hj : j ≤ L) : x (budget d j) ≤ L :=
      (show x (budget d j) ≤ x (budget d L) from
        visits_mono _ _ (budget_mono d hj)).trans (by omega)
    have hs := score_one d x hδ hδ' hK hL (by omega) h hx
    exact (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr hs)).trans hh
  exact (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr hp)).trans hh

variable [NeZero n]

/-- A quantitative lower bound for the eventual reached count. -/
theorem positive_lower (d : Fin (n+1) → ℕ) (B K R : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hK : 2 ≤ K) (hr : 2*K ≤ R) (hR : R ≤ n)
    (hd : ∀ i, 1 ≤ d i) (hb : ∀ i, d i ≤ B) (h : Margin n K R (density d) δ) :
    (R : ℝ) * (1 - (2*K : ℝ)*(2*K+1)/(2*((n : ℝ)+1)) -
      2*((B : ℝ)+1)*density d/(δ^3*((K : ℝ)-1))) ≤ mean d (n+1) := by
  let m := ∑ i, d i
  have hm : 2*K ≤ m :=
    (positive_budget d hd (show 2*K ≤ n+1 by omega)).trans (budget_le d _)
  have hs := score_mean d B hb hδ hK (by omega) hR
  have hc := collision_bound (n := n) m (2*K) (by omega) hm
  push_cast at hc
  have hw := expect_le_expect (s := univ) (fun (σ : Equiv.Perm (Fin (n+1))) _ =>
    expect_le_expect (s := univ) (fun (w : Tape n m) _ =>
      pointwise (d ∘ σ) w (fun i => hd (σ i)) hδ hδ' hK h))
  simp only [← mul_expect, expect_sub_distrib, Fintype.expect_const] at hw
  apply le_trans _ hw
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact sub_le_sub (sub_le_comm.mp hc) hs

end NetAccuracy
