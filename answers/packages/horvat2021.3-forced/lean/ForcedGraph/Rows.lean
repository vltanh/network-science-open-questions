module

public import ForcedGraph.Defs

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace ForcedGraph

/-- The high-rank form of the inequalities, `lem:ranks`. -/
theorem ranks (d : ℕ → ℕ) (n h : ℕ) (hn : h ≤ n)
    (ha : ∀ i < h, h ≤ d i) (hb : ∀ i, h ≤ i → i < n → d i ≤ h) :
    EG d n ↔ ∀ j ≤ h, Fits d n h j := by
  have eq (j : ℕ) (hJ : j ≤ h) :
      j * (j - 1) + ∑ i ∈ Ico j n, min j (d i) =
      j * (h - 1) + ∑ i ∈ Ico h n, min j (d i) := by
    rw [← sum_Ico_consecutive (fun i => min j (d i)) hJ hn]
    have he (i : ℕ) (hi : i ∈ Ico j h) : min j (d i) = j :=
      min_eq_left (hJ.trans (ha i (mem_Ico.mp hi).2))
    rw [sum_eq_card_nsmul he, Nat.card_Ico, smul_eq_mul, ← add_assoc]
    congr 1
    by_cases h0 : j = 0
    · simp [h0]
    have hs : j - 1 + (h - j) = h - 1 := by omega
    rw [mul_comm (h-j) j, ← mul_add, hs]
  constructor
  · intro he j hj
    unfold Fits
    rw [← eq j hj]
    exact he j (hj.trans hn)
  intro he j hj
  by_cases hJ : j ≤ h
  · rw [eq j hJ]; exact he j hJ
  have start := he h le_rfl
  unfold Fits at start
  have lo : h ≤ j := by omega
  induction j, lo using Nat.le_induction with
  | base => exact start
  | succ j hlo ih =>
    have prev : (∑ i ∈ range j, d i) ≤ j * (j-1) + ∑ i ∈ Ico j n, min j (d i) := by
      by_cases hl : j ≤ h
      · rw [eq j hl]; exact he j hl
      exact ih (by omega) hl
    rw [← sum_Ico_consecutive (fun i => min j (d i)) (Nat.le_succ j) hj] at prev
    have hh := hb j hlo hj
    rw [Nat.Ico_succ_singleton, sum_singleton, min_eq_right (by omega : d j ≤ j)] at prev
    have hm := sum_le_sum (s := Ico (j+1) n)
      (fun i _ => min_le_min_right (d i) (Nat.le_succ j))
    have hjj : j*(j-1) + j = j*j := by
      cases j with
      | zero => simp
      | succ k => simp only [Nat.succ_sub_one]; ring
    simp only [Nat.succ_eq_add_one] at prev hm
    rw [sum_range_succ, Nat.add_sub_cancel, add_mul, one_mul]
    omega

/-- Sufficiency of tests at the ends of the high runs, `lem:ends`. -/
theorem ends (d : ℕ → ℕ) (n h : ℕ) :
    (∀ j ≤ h, Fits d n h j) ↔
    (∀ j < h, j + 1 = h ∨ d j ≠ d (j+1) → Fits d n h (j+1)) := by
  constructor
  · exact fun hfit j hj _ => hfit _ hj
  intro he
  let X (j : ℕ) := ∑ i ∈ range j, d i
  let Y (j : ℕ) := j * (h - 1) + ∑ i ∈ Ico h n, min j (d i)
  have convex (j : ℕ) (hh : d j = d (j+1)) :
      2*X (j+1) + Y j + Y (j+2) ≤ X j + X (j+2) + 2*Y (j+1) := by
    have hcap := sum_le_sum (s := Ico h n) (fun i _ =>
      (show min j (d i) + min (j+2) (d i) ≤ 2*min (j+1) (d i) by omega))
    rw [sum_add_distrib, ← mul_sum] at hcap
    unfold X Y
    rw [sum_range_succ _ (j+1), sum_range_succ _ j, hh]
    nlinarith
  have forbid (j : ℕ) (hj : j ≤ h) :
      j < h → Y (j+1) < X (j+1) → X j + Y (j+1) < X (j+1) + Y j → False := by
    induction hj using Nat.decreasingInduction with
    | self => omega
    | of_succ j hj ih =>
      intro _ hbad hinc
      by_cases stop : j+1 = h ∨ d j ≠ d (j+1)
      · exact (he j hj stop).not_gt hbad
      have hh := convex j (by omega)
      exact ih (by omega) (show Y (j+2) < X (j+2) by omega)
        (show X (j+1) + Y (j+2) < X (j+2) + Y (j+1) by omega)
  intro j hj
  change X j ≤ Y j
  induction j with
  | zero => simp [X]
  | succ j ih =>
    have := ih (by omega)
    by_contra! hn
    exact forbid j (by omega) hj hn (by omega)

/-- Monotonicity under decreasing high and increasing low entries, `lem:improve`. -/
theorem improve (d e : ℕ → ℕ) (n h : ℕ)
    (hh : ∀ i < h, e i ≤ d i) (hl : ∀ i, h ≤ i → i < n → d i ≤ e i)
    (hfit : ∀ j ≤ h, Fits d n h j) :
    ∀ j ≤ h, Fits e n h j := by
  intro j hj
  have a := sum_le_sum (s := range j) (fun i hi => hh i (lt_of_lt_of_le (mem_range.mp hi) hj))
  have b := sum_le_sum (s := Ico h n) (fun i hi =>
    min_le_min_left j (hl i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2))
  exact a.trans ((hfit j hj).trans (Nat.add_le_add_left b _))

end ForcedGraph
