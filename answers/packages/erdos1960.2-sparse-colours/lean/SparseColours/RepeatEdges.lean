module

public import SparseColours.SamplingDefs
public import SparseColours.BlockDraws

/-! Interpolation by replacing one independent pair with a previously unused pair. -/

@[expose] public section

open Finset Filter
open scoped Classical
noncomputable section

namespace SparseColours.Repeated

open SparseColours.Occ

variable {n k d Γ : ℕ}
variable (q : ℕ) [NeZero q] (r : ℕ)

lemma mixed_eq (n k d : ℕ) : mixedSurvival q n r k d =
    avg fun ω : Fresh (Fin n) k => draws (feasible q r) d (lastGraph 0 ω.val) := by
  simp only [mixedSurvival,last_list,add_zero,edgeBag]

lemma mixed_base (n d : ℕ) : mixedSurvival q n r 0 d = drawSurvival q n r d := by
  have := Fintype.card_pos_iff.mp (fresh_pos (V:=Fin n) (Nat.zero_le _))
  simp [mixedSurvival,edgeBag,avg_const,drawSurvival]

lemma mixed_simple (hk : k ≤ n.choose 2) :
    mixedSurvival q n r k 0 = 1 - failureProb (Fin n) q r k := by
  rw [mixed_eq, failure_formula q r (show k ≤ lengthAll (Fin n) by simpa [lengthAll]),
      sub_sub_cancel]
  simp only [draws,survivesAt]
  congr 1
  exact Subsingleton.elim _ _

lemma compose_draws {E : Type} [Fintype E] (f : Multiset E → ℝ) (i j : ℕ) (x : Multiset E) :
    draws (draws f j) i x = draws f (i+j) x := by
  induction i generalizing x with
  | zero => simp [draws]
  | succ i ih => simp only [Nat.succ_add,draws,ih]

lemma condition_prefix (hn : 2 ≤ n) (hΓ : k ≤ Γ*n) (hk : k ≤ n.choose 2)
    {f : Graph (Fin n) → ℝ} (hf : ∀ x, 0 ≤ f x) (d : ℕ) :
    (avg fun ω : Fresh (Fin n) k => draws f d (lastGraph 0 ω.val)) ≤
      penalty Γ * draws f (k+d) 0 := by
  have h := fresh_avg (V:=Fin n) (by simpa) (Γ:=Γ) (L:=k)
    (by simpa) (by simpa [lengthAll])
    (f:=fun ω => draws f d (lastGraph 0 ω)) (fun _ => draws_nonneg hf _ _)
  rw [last_avg,compose_draws] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  exact Subsingleton.elim _ _

lemma loss_drawing {V : Type} [Fintype V] (x : Graph V) (d : ℕ) (e : Pair V) :
    draws (feasible q r) d x - draws (feasible q r) d (e ::ₘ x) =
      draws (fun y => charged q r y e) d x := by
  induction d generalizing x with
  | zero => exact charged_difference q r x e
  | succ d ih =>
    rw [draws,draws,draws,← avg_sub]
    simp only [Multiset.cons_swap _ e,ih]

lemma count_used (ω : Fresh (Fin n) k) (x : Graph (Fin n))
    (hx : lastGraph 0 ω.val ≤ x) :
    ∑ a ∈ unavailable ω, charged q r x a ≤
      2 * (r : ℝ) * (feasible q r x - feasible q (r-1) x) := by
  by_cases he : opt q x = r
  · obtain ⟨c,hc⟩ := exists_opt q x
    have hu : ∑ a ∈ unavailable ω, charged q r x a ≤ 2 * (cost q (lastGraph 0 ω.val) c : ℝ) := by
      rw [← used_count]
      refine sum_le_sum (fun a _ => ?_)
      by_cases ha : fatal q x a
      · simp [charged,clash,he,ha,(fatal_iff q x a).mp ha c hc]
      · simp only [charged,ha,and_false,ite_false,clash]
        split <;> norm_num
    refine hu.trans ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cost_mono q hx c))
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    rw [hc,he]
    by_cases hr : r = 0
    · simp [hr]
    · simp [feasible,he,show ¬r ≤ r-1 by omega]
  · have h : feasible q r x = feasible q (r-1) x := by
      unfold feasible
      split_ifs <;> first | rfl | omega
    simp [charged,he,h]

lemma compare_used (ω : Fresh (Fin n) k) (d : ℕ) :
    draws (fun x => ∑ a ∈ unavailable ω, charged q r x a) d (lastGraph 0 ω.val) ≤
      2 * (r : ℝ) * draws (fun x => feasible q r x - feasible q (r-1) x) d (lastGraph 0 ω.val) := by
  rw [← last_avg,← last_avg,← mul_avg]
  exact avg_le fun _ => count_used q r ω _ (last_le _ _)

end SparseColours.Repeated
