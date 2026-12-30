module

public import SparseColours.RepeatStep

/-! Controlling each effect of a repetition by a single crossing probability. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Repeated

open SparseColours.Occ

variable {n k d m Γ : ℕ} (q : ℕ) [NeZero q] (r : ℕ)

/-- Mass at the next step in the independent experiment. -/
def nextMass (q : ℕ) [NeZero q] (n r m : ℕ) : ℝ :=
  drawSurvival q n r m - drawSurvival q n r (m+1)

lemma next_mass (hn : 2 ≤ n) (m : ℕ) :
    nextMass q n r m = draws (fun x => avg (charged q r x)) m (0 : Graph (Fin n)) := by
  have := pair_nonempty (V:=Fin n) (by simpa)
  rw [nextMass,drawSurvival,drawSurvival,draws_succ,← draws_sub]
  apply draws_congr
  intro x _
  rw [show charged q r x = fun e => feasible q r x - feasible q r (e ::ₘ x)
      from funext fun e => (charged_difference q r x e).symm,avg_sub,avg_const]

lemma next_nonneg (hn : 2 ≤ n) (m : ℕ) : 0 ≤ nextMass q n r m := by
  rw [next_mass q r hn]
  exact draws_nonneg (fun x => avg_nonneg (charged_nonneg q r x)) _ _

lemma next_upper (hq : 3 ≤ q) (hn : 4 ≤ n) (hm : m ≤ Γ*n) :
    nextMass q n r m ≤ (Real.exp (4*Γ) * 6) / Real.sqrt n := by
  have h₀ : 2 ≤ Fintype.card (Fin n) := by simp; omega
  have h := transport_step h₀ m (feasible_nonneg q r)
    (fun x => by unfold feasible; split <;> norm_num)
    (fun x e he => by simp only [feasible,leaf_opt hq x e he])
  rw [Fintype.card_fin] at h
  change decay (Fin n) ^ m * nextMass q n r m ≤ _ at h
  have he := decay_bound (V:=Fin n) (m:=m) (Γ:=Γ) (by simpa) (by simpa)
  calc
    _ = 1 * nextMass q n r m := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right he (next_nonneg q r (by omega) m)
    _ ≤ _ := by rw [mul_assoc,mul_div_assoc]; exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

lemma mixed_loss (hn : 2 ≤ n) (hk : k < n.choose 2) (hΓ : k ≤ Γ*n) (d : ℕ) :
    0 ≤ mixedSurvival q n r k d - mixedSurvival q n r k (d+1) ∧
    mixedSurvival q n r k d - mixedSurvival q n r k (d+1) ≤
      penalty Γ * nextMass q n r (k+d) := by
  have := pair_nonempty (V:=Fin n) (by simpa)
  have hf (x : Graph (Fin n)) : 0 ≤ avg (charged q r x) :=
    avg_nonneg (charged_nonneg q r x)
  have hx (x : Graph (Fin n)) :
      draws (feasible q r) d x - draws (feasible q r) (d+1) x =
        draws (fun y => avg (charged q r y)) d x := by
    rw [draws_succ,← draws_sub]
    apply draws_congr
    intro y _
    rw [show charged q r y = fun e => feasible q r y - feasible q r (e ::ₘ y)
        from funext fun e => (charged_difference q r y e).symm,avg_sub,avg_const]
  rw [mixed_eq,mixed_eq,← avg_sub,next_mass q r hn]
  simp only [hx]
  exact ⟨avg_nonneg fun _ => draws_nonneg hf _ _,condition_prefix hn hΓ hk.le hf d⟩

lemma level_mark (x : Graph (Fin n)) :
    ((r:ℝ)+1) * (feasible q (r+1) x - feasible q r x) ≤ mark (charged q r) x := by
  have hf : atStage q r x * atStage q r x = atStage q r x := by
    unfold atStage; split <;> norm_num
  have hh := common_errors q r x 0
  simp only [add_zero,hf] at hh
  rw [atStage_eq] at hh
  refine hh.trans (mark_le _ ?_)
  rintro y e rfl
  exact mul_le_of_le_one_right (charged_nonneg _ _ _ _) (charged_le_one _ _ _ _)

lemma stage_mass (hn : 2 ≤ n) (m : ℕ) :
    (r:ℝ) * (drawSurvival q n r m - drawSurvival q n (r-1) m) ≤
      m * nextMass q n (r-1) (m-1) := by
  cases r with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (next_nonneg q _ hn _)
  | succ r =>
    cases m with
    | zero =>
      have he := atStage_zero (V:=Fin n) q r
      rw [atStage_eq] at he
      simp [drawSurvival,draws,he]
    | succ m =>
      have h := draws_le (level_mark (n:=n) q r) (m+1) 0
      rw [draws_mark,draws_mul,draws_sub] at h
      simp only [Nat.add_sub_cancel,Nat.cast_succ,next_mass q _ hn,drawSurvival]
      exact h

end SparseColours.Repeated
