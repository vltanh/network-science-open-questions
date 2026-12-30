module

public import MayerRatios.GhostScaled

@[expose] public section

namespace MayerRatios.Ghost.Family

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f g : Space d → ℝ} (F : Family f g)

lemma row_cap (hd : 0 < d) (hf : Repulsive f) (hg : Gate g) (j n : ℕ) :
    let t := activity (growth f)⁻¹
    row t (F.coeff t (j+n)) n ≤ prob n j := by
  intro t
  rw [F.shifted hf hg]
  exact mul_le_of_le_one_right (prob_nonneg n j) (site_cap hd hf hg n)

lemma exception (hd : 0 < d) (hf : Repulsive f) (hg : Gate g) (n j : ℕ) (hn : 12 ≤ n) :
    let t := activity (growth f)⁻¹
    rare t (1/16384) (F.coeff t (j+n)) n ≤ prob n j * penalty n j := by
  intro t
  have ht : 0 < t := by
    have hg : 0 < growth f := Real.exp_pos _
    unfold t activity
    positivity
  by_cases hj : 1024*j ≤ n
  · calc
      _ ≤ Real.exp (-(n:ℝ)/100) * (prob n j * ((growth f)⁻¹^n * rooted f n)) := by
        refine (F.short_bound ht hj).trans ?_
        refine (mul_le_mul_of_nonneg_left (few_kept hd hf hg hn j)
          (show 0 ≤ prefactor (j+n) * t^n by unfold prefactor; positivity)).trans_eq ?_
        rw [mul_left_comm _ (Real.exp _)]
        unfold t
        congr 1
        linear_combination rooted f n * factorial_cancel (growth f)⁻¹ n j
      _ ≤ Real.exp (-(n:ℝ)/100) * prob n j :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (prob_nonneg _ _) (cap hd hf n).2) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (prob_nonneg n j)
  exact (rare_le ht (F.coeff_pos ht _) (F.finite t _ _) _).trans
    ((F.row_cap hd hf hg j n).trans (le_mul_of_one_le_right (prob_nonneg n j)
      (penalty_large (lt_of_not_ge hj))))

lemma estimate (hd : 0 < d) (hf : Repulsive f) (hg : Gate g) (n : ℕ) :
    let t := activity (growth f)⁻¹
    rare t (1/16384) (pooled (F.coeff t)) n ≤ 4 * Real.exp (-(1/524288))^n := by
  intro t
  have ht : 0 < t := by
    have hg : 0 < growth f := Real.exp_pos _
    unfold t activity
    positivity
  have hs := F.exact_sum hf hg (growth f)⁻¹
  have hr := (transpose ht (F.coeff_pos ht) (F.finite t) hs (1/16384) n).2
  have upper (N : ℕ) : rare t (1/16384) (F.coeff t N) n ≤ row t (F.coeff t N) n :=
    rare_le ht (F.coeff_pos ht N) (F.finite t N n) _
  by_cases hn : 12 ≤ n
  · obtain ⟨B,hB,hB'⟩ := penalty_sum n (by omega)
    have hx := hasSum_le (F.exception hd hf hg n · hn) ((hasSum_nat_add_iff' n).mpr hr) hB
    refine (le_sub_iff_add_le.mpr (add_le_of_nonpos_right ?_)).trans (hx.trans hB')
    apply sum_nonpos
    intro N hN
    refine (upper N).trans_eq ?_
    rw [F.total,sum_eq_zero (fun T _ =>
      vanish (by simpa only [Fintype.card_fin] using mem_range.mp hN) T),mul_zero]
  exact (hasSum_le upper hr (hs n)).trans ((site_cap hd hf hg n).trans (penalty_small (by omega)))

end
end MayerRatios.Ghost.Family
