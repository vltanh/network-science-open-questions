module

public import LateClique.ClockLaw
public import LateClique.ComponentDefs

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

open Filter Topology

variable {d : ℕ} {M : ℕ → ℕ}

def cutoffIndex (m : ℕ) := ⌊log (log m)⌋₊

lemma cutoff_large : Tendsto cutoffIndex atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp log_nat_large)

lemma cutoff_small : Tendsto (fun m => (cutoffIndex m:ℝ)^3 / log m) atTop (𝓝 0) := by
  have hh := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
    (Real.tendsto_log_atTop.comp log_nat_large)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [log_nat_large.eventually_gt_atTop 0] with m hm using
      div_nonneg (by positivity) hm.le
  filter_upwards [log_nat_large.eventually_gt_atTop 1] with m hm
  simp only [Function.comp_apply,Real.exp_neg,Real.exp_log (zero_lt_one.trans hm),cutoffIndex]
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le (Real.log_nonneg hm.le)) 3)
    (zero_le_one.trans hm.le)

lemma cutoff_window : Window cutoffIndex := (windows_cube cutoff_large cutoff_small).1

lemma evenOrders_le (d : ℕ) : evenOrders d ≤ atTop := inf_le_left

lemma evenOrders_even (d : ℕ) : ∀ᶠ m in evenOrders d, Even (d*m) :=
  eventually_inf_principal.mpr (.of_forall fun _ h => h)

lemma cutoff_ready (hd : 2 ≤ d) :
    Tendsto (fun m => run d (indicator (fun G => ¬ ready d G)) (d*m/2-cutoffIndex m)
      (emptyGraph : Graph (Fin m))) atTop (𝓝 0) :=
by
  have hh := (clockLaw d hd cutoffIndex cutoff_large cutoff_small 1 zero_lt_one).const_sub 1
  rw [sub_self] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (.of_forall fun _ => (prob_bounds _ _ _ _).1) (.of_forall fun m => ?_)
  let fail := indicator (fun G : Graph (Fin m) => ¬ ready d G)
  let ok (G : Graph (Fin m)) (x : ℝ) : ℝ := if ready d G ∧ |x| ≤ 1 then 1 else 0
  have h (G : Graph (Fin m)) (x : ℝ) : fail G + ok G x ≤ 1 := by
    unfold fail ok indicator
    by_cases hg : ready d G <;> simp [hg]
    split <;> norm_num
  have ht := track_mono d (d*m/2-cutoffIndex m) emptyGraph (center d m (cutoffIndex m)) h
  rw [track_plus,track_run,track_const] at ht
  exact le_sub_iff_add_le.mpr ht

end LateClique
