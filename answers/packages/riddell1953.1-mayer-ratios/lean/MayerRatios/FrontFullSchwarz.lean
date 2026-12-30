module

public import MayerRatios.FrontFullAnalytic
public import Mathlib.Analysis.Complex.Schwarz

@[expose] public section

namespace MayerRatios.Front.Full

open Filter Topology Finset MeasureTheory Metric Asymptotics
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {A : Set (Space d)}
    {N : ℕ} {s t H V : ℝ}

def partialLog (f : Space d → ℝ) (A : Set (Space d)) (N : ℕ) (z : ℂ) :=
  ∑ k ∈ range (N+1), (clusterCoeff f A k:ℂ)*z^k

/-- The quotient by the exponential of the truncated logarithm has the same zeros. -/
def quotient (f : Space d → ℝ) (A : Set (Space d)) (N : ℕ) (z : ℂ) :=
  gasSum f A z * Complex.exp (-partialLog f A N z)

lemma partial_zero (f : Space d → ℝ) (A : Set (Space d)) (N : ℕ) :
    partialLog f A N 0 = 0 := by
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : k = 0
  · simp [hk,clusterCoeff]
  simp [zero_pow hk]

lemma partial_diff (f : Space d → ℝ) (A : Set (Space d)) (N : ℕ) :
    Differentiable ℂ (partialLog f A N) := by
  unfold partialLog
  fun_prop

lemma quotient_zero (hf : Repulsive f) (hA : MeasurableSet A) (hV : volume A ≠ ⊤) (N : ℕ) :
    quotient f A N 0 = 1 := by
  rw [quotient,(Zeros.entire_region hf hA hV).2.1,partial_zero,neg_zero,Complex.exp_zero,mul_one]

lemma remainder (hd : 0 < d) (hf : Repulsive f) (hA : MeasurableSet A) (hV : volume A ≠ ⊤)
    (N : ℕ) :
    (fun z => clusterSum f A z - partialLog f A N z) =O[𝓝 (0:ℂ)] fun z => ‖z‖^(N+1) := by
  have h := (expansion hd hf hA hV).isBigO_sub_partialSum_pow (N+1)
  simpa only [zero_add,FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,partialLog] using h

lemma flat (hd : 0 < d) (hf : Repulsive f) (hA : MeasurableSet A) (hV : volume A ≠ ⊤) (N : ℕ) :
    (fun z => quotient f A N z - quotient f A N 0) =o[𝓝 (0:ℂ)] fun z => ‖z - 0‖^N := by
  have ht : ContinuousAt (fun z => ‖clusterSum f A z - partialLog f A N z‖) 0 :=
    ((expansion hd hf hA hV).continuousAt.sub (partial_diff f A N 0).continuousAt).norm
  have hb : ∀ᶠ z in 𝓝 (0:ℂ), ‖clusterSum f A z - partialLog f A N z‖ ≤ 1 :=
    ht.eventually (ge_mem_nhds (by simp [cluster_zero,partial_zero]))
  have hp : (fun z => quotient f A N z - quotient f A N 0) =O[𝓝 (0:ℂ)]
      fun z => clusterSum f A z - partialLog f A N z := by
    refine isBigO_iff.mpr ⟨2,?_⟩
    filter_upwards [hb,ball_mem_nhds (0:ℂ) (activityLaw hd hf).1] with z hz hz'
    have he := (volumeExp hd hf hA hV z (mem_ball_zero_iff.mp hz').le).2.2.1
    rw [quotient_zero hf hA hV,quotient,he,← Complex.exp_add,← sub_eq_add_neg]
    exact Complex.norm_exp_sub_one_le hz
  refine (hp.trans (remainder hd hf hA hV N)).trans_isLittleO ?_
  have hn : Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) := by simpa using continuous_norm.tendsto (0:ℂ)
  simpa only [sub_zero,Function.comp_def] using
    (isLittleO_pow_pow (Nat.lt_succ_self N)).comp_tendsto hn

lemma partial_bound (f : Space d → ℝ) (A : Set (Space d)) (N : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ t) : ‖partialLog f A N z‖ ≤ headSum f A t N := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz k) (abs_nonneg _)

lemma quotient_bound (hf : Repulsive f) (hA : MeasurableSet A) (hV : volume A ≠ ⊤)
    (hv : volume.real A ≤ V) (hh : headSum f A t N ≤ H) {z : ℂ} (hz : ‖z‖ ≤ t) :
    ‖quotient f A N z‖ ≤ Real.exp (V*t+H) := by
  rw [quotient,norm_mul,Complex.norm_exp,Real.exp_add]
  have hm := (measureReal_nonneg (μ := volume) (s := A)).trans hv
  refine mul_le_mul (((Zeros.entire_region hf hA hV).2.2 z).trans
    (Real.exp_le_exp.mpr (mul_le_mul hv hz (norm_nonneg _) hm)))
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
  exact (Complex.re_le_norm _).trans (by rw [norm_neg]; exact (partial_bound f A N hz).trans hh)

/-- A zero at modulus below s gives a lower bound on the positive Taylor section. -/
lemma schwarz (hd : 0 < d) (hf : Repulsive f) (hA : MeasurableSet A) (hV : volume A ≠ ⊤)
    (hv : volume.real A ≤ V) (hh : headSum f A t N ≤ H) (hst : s < t)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) s) (he : gasSum f A z = 0) :
    1 ≤ (Real.exp (V*t+H) + 1) * (s/t)^(N+1) := by
  have hs := mem_ball_zero_iff.mp hz
  have ht := (norm_nonneg z).trans (hs.trans hst).le
  have hq : Differentiable ℂ (quotient f A N) :=
    (Zeros.entire_region hf hA hV).1.mul (partial_diff f A N).neg.cexp
  have hm : Set.MapsTo (quotient f A N) (ball 0 t)
      (closedBall (quotient f A N 0) (Real.exp (V*t+H) + 1)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm,quotient_zero hf hA hV]
    exact (norm_sub_le _ _).trans
      (add_le_add (quotient_bound hf hA hV hv hh (mem_ball_zero_iff.mp hw).le) norm_one.le)
  have hc := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hq.differentiableOn hm
    (flat hd hf hA hV N) (mem_ball_zero_iff.mpr (hs.trans hst))
  rw [quotient_zero hf hA hV,quotient,he,zero_mul,dist_zero_left,norm_one,dist_zero_right] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hs.le ht) _) (by positivity))

end
end MayerRatios.Front.Full
