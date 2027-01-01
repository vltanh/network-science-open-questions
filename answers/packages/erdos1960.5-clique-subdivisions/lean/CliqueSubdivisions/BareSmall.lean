module

public import CliqueSubdivisions.BareEmpty
public import CliqueSubdivisions.BarePrefix
public import CliqueSubdivisions.ArrivalClock

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions
namespace Bare

open Forest

/-- Intermediate parameter with diverging cubic scale and vanishing quartic scale. -/
def cutoff (n : ℕ) : ℝ := (n:ℝ) ^ (-(3/10:ℝ))

lemma cutoff_zero : Tendsto cutoff atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/10)).comp tendsto_natCast_atTop_atTop

lemma cutoff_growth :
    Tendsto (fun n : ℕ => (n:ℝ) * cutoff n ^ 3 / Real.log n) atTop atTop := by
  have he : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)^(1/10:ℝ)) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/10)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_pos (Real.log_pos (by exact_mod_cast hn)) (Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (show 0 < n by omega)) _)
  apply (tendsto_inv_nhdsGT_zero.comp he).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  change (Real.log n / (n:ℝ)^(1/10:ℝ))⁻¹ = _
  rw [inv_div, cutoff, ← Real.rpow_mul_natCast hn'.le, mul_comm, ← Real.rpow_add_one hn'.ne']
  norm_num

private lemma cutoff_shift :
    Tendsto (fun n : ℕ => cutoff n * (n:ℝ)^(1/((4:ℕ):ℝ))) atTop (𝓝 0) := by
  apply ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/20)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [cutoff, ← Real.rpow_add (Nat.cast_pos.mpr hn)]
  norm_num [Function.comp]

private lemma cutoff_four :
    Tendsto (fun n : ℕ => (n:ℝ) * cutoff n ^ 4 * 2) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).mul_const 2
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [cutoff, ← Real.rpow_mul_natCast hn'.le, mul_comm (n:ℝ), ← Real.rpow_add_one hn'.ne']
  norm_num [Function.comp]

private lemma step_parameter {n m : ℕ} {z : ℝ} (hn : 0 < n)
    (hm : 2*(m:ℝ) = n * parameter z) :
    rescaled n 4 m = (parameter z - 1) * (n:ℝ)^(1/((4:ℕ):ℝ)) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [rescaled, width, hm, Real.rpow_sub hn', Real.rpow_one]
  field_simp


private lemma small_time {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ tail (intensity 4 t) 1 < ε := by
  have ht : Tendsto (fun t => tail (intensity 4 t) 1) (𝓝[>] 0) (𝓝 0) := by
    simpa only [tail_zero (D:=4) (b:=1) le_rfl (by norm_num) (le_refl (0:ℝ))] using
      ((tail_continuous 4 1).continuousAt (x:=0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (ht.eventually_lt_const he)).exists

/-- Uniform estimate below the intermediate parameter under both sampling laws. -/
lemma small_histogram {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ℝ, ∀ w : EdgeSet n → ℝ,
      0 < z → z ≤ cutoff n → AtParameter n z w →
      variation (graphMass w) (poissonSequence (degreeRates n z)) < ε := by
  obtain ⟨t, ht, hε⟩ := small_time (half_pos he)
  have hi := Pivot.count_positive (D:=4) le_rfl 1 ht
  have hf := Arrival.time_tail 4 1 le_rfl (by norm_num) (fun _ => t) t tendsto_const_nhds
  filter_upwards [eventually_gt_atTop 0,
    cutoff_zero.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    cutoff_shift.eventually_lt_const ht,
    cutoff_four.eventually_lt_const (half_pos he),
    edge_scale 4 le_rfl t ht, hi.eventually_lt_const hε, hf.eventually_lt_const hε]
    with n hn hc htime hfour hedge hind hstep
  intro z w hz hzc hw
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs : z ≤ 1/2 := hzc.trans hc.le
  have hu : parameter z - 1 ≤ cutoff n := by
    apply le_trans _ hzc
    nlinarith only [parameter_upper hz, mul_le_mul_of_nonneg_left hs hz.le]
  have ht' : (parameter z - 1) * (n:ℝ)^(1/((4:ℕ):ℝ)) ≤ t :=
    (mul_le_mul_of_nonneg_right hu (by positivity)).trans htime.le
  have hq : (n:ℝ) * z^4 * 2 < ε/2 := by
    refine lt_of_le_of_lt ?_ hfour
    gcongr
  have bound (v : EdgeSet n → ℝ) (hv : ∀ S, 0 ≤ v S) (hv₁ : ∑ S, v S = 1)
      (hp : prob v (hubs 4 1) < ε/2) :
      variation (graphMass v) (poissonSequence (degreeRates n z)) < ε :=
    lt_of_le_of_lt (empty_bound hv hv₁ hz hs)
      ((add_lt_add hp hq).trans_eq (add_halves ε))
  rcases hw with rfl | ⟨m, hm, rfl⟩
  · have h₀ : 0 ≤ parameter z / n := (div_pos (parameter_pos hz) hn').le
    have hp : parameter z / n ≤ edgeProb n 4 t := by
      rw [div_le_iff₀ hn', mul_comm]
      suffices parameter z - 1 ≤ (n:ℝ) * edgeProb n 4 t - 1 by linarith only [this]
      refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (n:ℝ)^(1/((4:ℕ):ℝ)))
      exact ht'.trans_eq hedge.symm
    rw [show z / ((n:ℝ)*(1 - Real.exp (-z))) = parameter z / n by
      rw [parameter, div_div, mul_comm]]
    have hu₁ := (edgeProb_mem n 4 t).2
    exact bound _ (independent_nonneg h₀ (hp.trans hu₁)) (independent_sum _ _)
      (lt_of_le_of_lt (independent_mono h₀ hp hu₁ _ (hubs_mono 4 1)) hind)
  · have hm' : rescaled n 4 m ≤ t := (step_parameter (z:=z) hn hm).trans_le ht'
    apply bound _ (prefix_nonneg n m) (prefix_sum n m)
    rw [prefix_prob]
    exact lt_of_le_of_lt (prob_mono uniform_nonneg fun _ h => byTime_of_step hn hm' h) hstep

end Bare
end CliqueSubdivisions
