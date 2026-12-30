module

public import MayerRatios.ZerosGas
public import MayerRatios.ZerosPower
public import MayerRatios.ZerosLog
public import MayerRatios.ZerosFactor

@[expose] public section

namespace MayerRatios.Zeros

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d N k : ℕ} {f : Space d → ℝ} {T : ℝ} {w : Fin k → ℂ} {G : ℂ → ℂ}

lemma compare_rates (hd : 0 < d) (hf : Repulsive f) (hN : 0 < N)
    (hT : 1 ≤ T) (hG : Differentiable ℂ G) (h₀ : G 0 = 1)
    (he : ∀ z, gasSum f (cube d N) z = G z * ∏ i, (1+w i*z))
    (hb : ∀ z, ‖z‖ < 2 * T → G z ≠ 0 ∧ ‖G z‖ ≤ Real.exp (6 * (N:ℝ)^d * T))
    (n : ℕ) :
    |rates w n - finiteShift f N n| ≤ 12 * (n+2:ℝ) * (N:ℝ)^d / T^(n+1) := by
  obtain ⟨g,hg,hg₀,hge,hgb⟩ := log_remainder hG h₀
    (by positivity : 0 < (N:ℝ)^d) hT hb
  have hr : 0 < radius f := inv_pos.mpr (mul_pos hf.pos (Real.exp_pos _))
  have h := power_sums (Z := gasSum f (cube d N)) (b := clusterCoeff f (cube d N))
    w hg hg₀ (by simp [clusterCoeff]) (by
      filter_upwards [hge,Metric.ball_mem_nhds (0:ℂ) hr] with z hz hz'
      have hu := volumeExp hd hf measurableSet_Icc (Box.cubeFinite d N) z
        (show ‖z‖ ≤ radius f from (show ‖z‖ < radius f by simpa using hz').le)
      exact ⟨by rw [he,hz],hu.2.1,hu.2.2.1⟩) n
  rw [show ((-1:ℂ)^(n+1) * (n+2:ℂ) * clusterCoeff f (cube d N) (n+2)) =
      (finiteShift f N n:ℂ) by unfold finiteShift; push_cast; rfl] at h
  have h₁ := Complex.abs_re_le_norm ((∑ i, w i^(n+2)) - (finiteShift f N n:ℂ))
  rw [Complex.sub_re,Complex.re_sum,Complex.ofReal_re,h,norm_div,norm_mul,norm_pow,norm_neg,
    norm_one,one_pow,one_mul,Complex.norm_natCast] at h₁
  refine h₁.trans ?_
  refine (div_le_div_of_nonneg_right (hgb n) (Nat.cast_nonneg _)).trans_eq ?_
  rw [Nat.factorial_succ (n+1),Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

end
end MayerRatios.Zeros
