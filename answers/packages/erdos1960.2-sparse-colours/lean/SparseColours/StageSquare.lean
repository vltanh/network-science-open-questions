module

public import SparseColours.StagePair

@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace SparseColours.Occ

variable {E : Type} [Fintype E] (F : Multiset E → ℝ)

def row (L : ℕ) (x : Multiset E) :=
  F x * draws F 0 x + 2 * ∑ k ∈ range L, F x * draws F (k+1) x

lemma row_zero (x : Multiset E) : row F 0 x = F x ^ 2 := by simp [row,draws,sq]

lemma row_next (L : ℕ) (x : Multiset E) :
    row F (L+1) x = F x^2 + 2 * F x * avg (fun e => forward F (L+1) (e ::ₘ x)) := by
  simp only [row,draws,forward,avg_sum,← mul_sum,sq,mul_assoc]

lemma evolution [Nonempty E] (i L : ℕ) :
    draws (pathSquare F (L+1)) i 0 =
      draws (row F (L+1)) i 0 + draws (pathSquare F L) (i+1) 0 := by
  have he : pathSquare F (L+1) = fun x =>
      row F (L+1) x + avg fun e => pathSquare F L (e ::ₘ x) :=
    funext fun x => by rw [square_step,row_next]
  rw [he,draws_add,draws_succ (pathSquare F L)]

lemma draws_square_zero (i : ℕ) : draws (pathSquare F 0) i 0 = draws (row F 0) i 0 := by
  have h : pathSquare F 0 = row F 0 :=
    funext fun x => by simp [row_zero,pathSquare,total,history]
  rw [h]

variable {V : Type} [Fintype V] (q : ℕ) [NeZero q] (j : ℕ)

lemma stage_row (hn : 2 ≤ Fintype.card V) (i L : ℕ) :
    (j+1:ℝ) * draws (E := Pair V) (row (atStage q j) L) (i+1) 0 ≤
      (i+1:ℝ) * draws (E := Pair V) (row (activity q j) L) i 0 := by
  unfold row
  simp only [draws_add,draws_mul,draws_sum,mul_add]
  refine add_le_add (stage_lag q j hn _ _) ?_
  rw [mul_left_comm _ (2:ℝ),mul_left_comm ((i:ℝ)+1) (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun k _ => stage_lag q j hn i (k+1)



lemma stage_square (hn : 2 ≤ Fintype.card V) (i L : ℕ) :
    (j+1:ℝ) * draws (E := Pair V) (pathSquare (atStage q j) L) (i+1) 0 ≤
      (L+i+1:ℝ) * draws (E := Pair V) (pathSquare (activity q j) L) i 0 := by
  have := pair_nonempty hn
  induction L generalizing i with
  | zero =>
    rw [Nat.cast_zero,zero_add,draws_square_zero,draws_square_zero]
    exact stage_row q j hn _ _
  | succ L ih =>
    have h := stage_row q j hn i (L+1)
    have hu := ih (i+1)
    have hp : 0 ≤ draws (E := Pair V) (row (activity q j) (L+1)) i 0 := by
      refine draws_nonneg (fun x => ?_) _ _
      rw [row_next]
      exact add_nonneg (sq_nonneg _) (mul_nonneg
        (mul_nonneg (by norm_num) (activity_nonneg _ _ _))
        (avg_nonneg fun _ => forward_nonneg (activity_nonneg q j) _ _))
    rw [evolution,evolution]
    rw [Nat.cast_succ] at hu ⊢
    linarith only [h,hu,mul_nonneg (add_nonneg (Nat.cast_nonneg (α:=ℝ) L) zero_le_one) hp]

lemma total_atStage (x : Graph V) {L : ℕ} (ω : Fin L → Pair V) :
    total (atStage q j) x ω = total (feasible q (j+1)) x ω - total (feasible q j) x ω := by
  simp only [total,atStage_eq,sum_sub_distrib]

theorem stage_second (q : ℕ) [NeZero q] {V : Type} [Fintype V]
    (hn : 2 ≤ Fintype.card V) (j L : ℕ) :
    (j+1:ℝ) * avg (fun ω : Fin (L+1) → Pair V =>
      (total (feasible q (j+1)) 0 ω - total (feasible q j) 0 ω)^2) ≤
    (L+1:ℝ) * avg (fun ω : Fin L → Pair V => total (activity q j) 0 ω ^ 2) := by
  have := pair_nonempty hn
  have he := evolution (E:=Pair V) (atStage q j) 0 L
  have hu := stage_square q j hn 0 L
  have hz : row (atStage (V:=V) q j) (L+1) 0 = 0 := by
    simp [row_next,atStage_zero]
  rw [draws,draws,hz,zero_add] at he
  rw [← he,draws,Nat.cast_zero,add_zero] at hu
  simpa only [pathSquare,total_atStage] using hu

end SparseColours.Occ
