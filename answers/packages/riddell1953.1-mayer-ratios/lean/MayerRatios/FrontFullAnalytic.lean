module

public import MayerRatios.FrontDefs
public import MayerRatios.ZerosGas
public import MayerRatios.ZerosLog

@[expose] public section

namespace MayerRatios.Front.Full

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {A : Set (Space d)} {r s : ℝ}

lemma expansion (hd : 0 < d) (hf : Repulsive f) (hA : MeasurableSet A) (hV : volume A ≠ ⊤) :
    HasFPowerSeriesAt (clusterSum f A)
      (.ofScalars ℂ (fun n => (clusterCoeff f A n : ℂ))) 0 := by
  apply hasFPowerSeriesAt_iff'.mpr
  filter_upwards [ball_mem_nhds (0:ℂ) (activityLaw hd hf).1] with z hz
  have hs := (volumeExp hd hf hA hV z (mem_ball_zero_iff.mp hz).le).2.1
  refine hs.hasSum.congr_fun fun n => ?_
  simp [mul_comm]

lemma cluster_zero (f : Space d → ℝ) (A : Set (Space d)) : clusterSum f A 0 = 0 := by
  rw [clusterSum,tsum_eq_single 0]
  · simp [clusterCoeff]
  intro n hn
  simp [zero_pow hn]

lemma local_log {G : ℂ → ℂ} (hc : ContinuousAt G 0) (h₀ : G 0 = 0) :
    ∀ᶠ z in 𝓝 (0:ℂ), Complex.log (Complex.exp (G z)) = G z := by
  have h := (Complex.continuous_im.tendsto (G 0)).comp hc
  rw [h₀,Complex.zero_im] at h
  filter_upwards [h.eventually (eventually_gt_nhds (neg_lt_zero.mpr Real.pi_pos)),
    h.eventually (eventually_lt_nhds Real.pi_pos)] with z hl hr
  exact Complex.log_exp hl hr.le

lemma log_coeff (hd : 0 < d) (hf : Repulsive f) (hA : MeasurableSet A) (hV : volume A ≠ ⊤)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hg₀ : g 0 = 0)
    (he : ∀ᶠ z in 𝓝 (0:ℂ), gasSum f A z = Complex.exp (g z)) (k : ℕ) :
    (clusterCoeff f A k : ℂ) = iteratedDeriv k g 0 / k.factorial := by
  have h := expansion hd hf hA hV
  have hh : ∀ᶠ z in 𝓝 (0:ℂ), clusterSum f A z = g z := by
    filter_upwards [ball_mem_nhds (0:ℂ) (activityLaw hd hf).1,he,
      local_log h.continuousAt (cluster_zero _ _),local_log hg.continuousAt hg₀]
      with z hz h₁ h₂ h₃
    have h₄ := (volumeExp hd hf hA hV z (mem_ball_zero_iff.mp hz).le).2.2.1
    exact h₂.symm.trans ((congrArg Complex.log (h₄.symm.trans h₁)).trans h₃)
  exact congrFun (FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    (h.eq_formalMultilinearSeries_of_eventually hg.hasFPowerSeriesAt hh)) k

/-- On a zero-free disk, the ideal-gas estimate gives a geometric bound per unit volume. -/
lemma zero_free_cap (hd : 0 < d) (hf : Repulsive f) (hA : MeasurableSet A)
    (hv : 0 < volume.real A) (hr : 0 < r) (hs : r < s)
    (hne : ∀ z ∈ ball (0:ℂ) s, gasSum f A z ≠ 0) (k : ℕ) :
    |clusterCoeff f A k| / volume.real A ≤ (2*s*r/(s-r)) / r^k := by
  have hV := (ENNReal.toReal_pos_iff.mp hv).2.ne
  have hp := hr.trans hs
  obtain ⟨hD,h₀,hZ⟩ := Zeros.entire_region hf hA hV
  obtain ⟨g,hg,hg₀,he⟩ := Zeros.log_ball hD h₀ hp hne
  have hm : Set.MapsTo g (ball 0 s) {z : ℂ | z.re ≤ volume.real A * s} := by
    intro z hz
    have h := hZ z
    rw [he z hz,Complex.norm_exp,Real.exp_le_exp] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hz).le hv.le)
  have hsub : closedBall (0:ℂ) r ⊆ ball 0 s := closedBall_subset_ball hs
  have hb (z : ℂ) (hz : z ∈ sphere (0:ℂ) r) : ‖g z‖ ≤ 2*(volume.real A*s)*r/(s-r) := by
    have h := Complex.borelCaratheodory_zero (mul_pos hv hp) hg hm hp
      (hsub (sphere_subset_closedBall hz)) hg₀
    rwa [show ‖z‖ = r from mem_sphere_zero_iff_norm.mp hz] at h
  have hd' := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr
    (hg.diffContOnCl_ball hsub) hb
  have heq := log_coeff hd hf hA hV (hg.analyticOnNhd isOpen_ball _ (mem_ball_self hp))
    hg₀ (eventually_of_mem (ball_mem_nhds _ hp) he) k
  rw [← Real.norm_eq_abs,← Complex.norm_real,heq,norm_div,Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hd'
    (Nat.cast_nonneg _)) hv.le).trans_eq ?_
  field_simp

end
end MayerRatios.Front.Full
