module

public import CutCredit.Projection

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace CutCredit

variable {V : Type}

private def loss (a : V → ℝ) (S : Finset V) : ℝ :=
  (if S = ∅ then 1 else 0) + ∑ i ∈ S, (if S = {i} then 1 - a i else 0)

private theorem wide (a : V → ℝ) (S : Finset V) (h : 2 ≤ S.card) : loss a S = 0 := by
  have he : S ≠ ∅ := by rintro rfl; simp at h
  have hs (i : V) : S ≠ {i} := by rintro rfl; simp at h
  simp [loss, he, hs]

private theorem bound (a : V → ℝ) (S : Finset V) :
    min 1 (left a S) ≤ 1 - loss a S := by
  by_cases h : S.card = 0
  · rw [card_eq_zero.mp h]
    simp [loss, left]
  by_cases g : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp g
    simp [loss, left]
  rw [wide a S (by omega), sub_zero]
  exact min_le_left _ _

private theorem half (S : Finset V) :
    min 1 (left (fun _ => 1/2) S) = 1 - loss (fun _ => 1/2) S := by
  by_cases h : S.card = 0
  · rw [card_eq_zero.mp h]
    simp [loss, left]
  by_cases g : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp g
    norm_num [loss, left]
  have k : 2 ≤ S.card := by omega
  rw [wide _ S k, sub_zero, min_eq_left]
  have q : (2:ℝ) ≤ S.card := by exact_mod_cast k
  simp only [left, sum_const, nsmul_eq_mul]
  linarith

private theorem lossLe (a : V → ℝ) (ha : ∀ i, box (a i)) (S : Finset V) :
    loss a S ≤ 1 := by
  have h : 0 ≤ min 1 (left a S) :=
    le_min zero_le_one (sum_nonneg fun i _ => (ha i).1)
  linarith [bound a S]

variable [Fintype V]

private def room (a : V → ℝ) (S : Finset V) : ℝ :=
  1 - loss a S - loss (fun i => 1 - a i) Sᶜ

private theorem roomNonneg (hm : 3 ≤ Fintype.card V)
    (a : V → ℝ) (ha : ∀ i, box (a i)) (S : Finset V) : 0 ≤ room a S := by
  have tall : 2 ≤ S.card ∨ 2 ≤ Sᶜ.card := by rw [card_compl]; omega
  unfold room
  rcases tall with h|h
  · rw [wide _ _ h, sub_zero]
    exact sub_nonneg.mpr (lossLe _ (fun i =>
      ⟨sub_nonneg.mpr (ha i).2, sub_le_self _ (ha i).1⟩) _)
  · rw [wide _ _ h, sub_zero]
    exact sub_nonneg.mpr (lossLe a ha S)

private theorem total (a : V → ℝ) : ∑ S, loss a S = 1 + ∑ i, (1 - a i) := by
  have h (S : Finset V) : loss a S =
      (if S = ∅ then 1 else 0) + ∑ i, (if S = {i} then 1 - a i else 0) := by
    unfold loss
    congr 1
    exact sum_subset (subset_univ S) (fun i _ hi =>
      ite_eq_right (by intro he; exact hi (by rw [he]; simp)))
  simp_rw [h]
  rw [sum_add_distrib, sum_comm]
  simp

private theorem sumRoom (a : V → ℝ) :
    ∑ S, room a S = (2:ℝ)^Fintype.card V - Fintype.card V - 2 := by
  let b := fun i => 1 - a i
  have h : ∑ S : Finset V, loss b Sᶜ = ∑ S, loss b S :=
    Fintype.sum_bijective (fun S => Sᶜ)
      (Function.Involutive.bijective (fun S => compl_compl S)) _ _ (fun _ => rfl)
  change ∑ S : Finset V, (1 - loss a S - loss b Sᶜ) = _
  rw [sum_sub_distrib, sum_sub_distrib, h, total, total]
  simp only [b, sub_sub_cancel, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Aggregate credit for a family of distinct cuts. See `thm:ceiling`. -/
theorem ceiling (V : Type) [Fintype V] (hm : 3 ≤ Fintype.card V)
    (a : V → ℝ) (ha : ∀ i, box (a i)) (F : Finset (Finset V)) :
    ∑ S ∈ F, rebate a S ≤ (2:ℝ)^Fintype.card V - Fintype.card V - 2 := by
  refine le_trans (sum_le_univ_sum_of_nonneg (fun _ => le_max_left _ _)) ?_
  rw [← sumRoom a]
  apply sum_le_sum
  intro S _
  refine max_le (roomNonneg hm a ha S) ?_
  have k := bound a S
  have l := bound (fun i => 1 - a i) Sᶜ
  change -(1 - min 1 (left (fun i => 1 - a i) Sᶜ) - min 1 (left a S)) ≤ _
  unfold room
  linarith

/-- Equal half potentials attain the aggregate bound with no positive jumps. See `thm:midpoint`. -/
theorem midpoint (V : Type) [Fintype V] (hm : 3 ≤ Fintype.card V) :
    let a : V → ℝ := fun _ => 1/2
    (∀ S, jump false (left a S) (right a S) ≤ 0) ∧
    ∑ S, rebate a S = (2:ℝ)^Fintype.card V - Fintype.card V - 2 := by
  let a := fun _ : V => (1:ℝ)/2
  have eq : (fun i => 1 - a i) = a := by funext; norm_num [a]
  have val (S : Finset V) : -jump false (left a S) (right a S) = room a S := by
    change -(1 - min 1 (left (fun i => 1 - a i) Sᶜ) - min 1 (left a S)) = _
    unfold room
    rw [eq, half, half]
    ring
  have hn (S : Finset V) := roomNonneg hm a (fun _ => by norm_num [a, box]) S
  refine ⟨fun S => neg_nonneg.mp ((val S).symm ▸ hn S), ?_⟩
  rw [← sumRoom a]
  exact sum_congr rfl fun S _ => by
    change max 0 (-jump false (left a S) (right a S)) = _
    rw [val S, max_eq_right (hn S)]

private theorem grows (n : ℕ) (h : 3 ≤ n) : 3*(n:ℝ) ≤ 2^n + 1 := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    have k : (3:ℝ) ≤ n := by exact_mod_cast h
    rw [Nat.cast_succ, pow_succ]
    linarith

/-- The all-cut relaxation has zero cost on the parallel paths. See `thm:collapse`. -/
theorem collapse (V : Type) [Fintype V] (hm : 3 ≤ Fintype.card V) :
    let a : V → ℝ := fun _ => 1/2
    let z : V → ℝ := fun _ => 0
    legs a z z a a ∧ cost z z = 0 ∧
    rows false univ (left a) (right a) (fun _ => 0) (fun _ => 1) (2 * cost a a) 3 := by
  let a := fun _ : V => (1:ℝ)/2
  obtain ⟨hn,hs⟩ := midpoint V hm
  refine ⟨fun _ => by norm_num [box], by simp [cost], ?_⟩
  apply (project _ _ _ _ _ _ _ _ _ ?_).mpr
  · refine ⟨fun S _ => hn S, ?_⟩
    have eq (S : Finset V) : rebate a S = -jump false (left a S) (right a S) :=
      max_eq_right (neg_nonneg.mpr (hn S))
    change ∑ S, rebate a S = _ at hs
    simp_rw [eq] at hs
    rw [sum_neg_distrib] at hs
    have cc : cost a a = Fintype.card V := by simp [cost, a]; ring
    change 2 * cost a a + ∑ S, 1 * jump false (left a S) (right a S) ≤ 3
    simp only [cc, one_mul]
    linarith [grows _ hm]
  · exact fun _ _ => ⟨sum_nonneg fun _ _ => by norm_num,
      sum_nonneg fun _ _ => by norm_num, by norm_num⟩

end CutCredit
