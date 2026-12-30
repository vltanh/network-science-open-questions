module

public import MayerRatios.Logarithm
public import MayerRatios.ZerosScore
public import MayerRatios.Confined

@[expose] public section

namespace MayerRatios.Zeros

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped NNReal

variable {m d N : ℕ} {f : Space d → ℝ} {D : Set (Space d)}

lemma entire_region (hf : Repulsive f) (hD : MeasurableSet D) (hV : volume D ≠ ⊤) :
    Differentiable ℂ (gasSum f D) ∧ gasSum f D 0 = 1 ∧
      ∀ z, ‖gasSum f D z‖ ≤ Real.exp (volume.real D * ‖z‖) := by
  obtain ⟨h₀,hg,_⟩ := volumeRecursion hf hD hV
  have hs := Finite.gas_summable _ _ hg
  refine ⟨?_,?_,?_⟩
  · let a := fun n => (gasCoeff f D n : ℂ)
    let p := FormalMultilinearSeries.ofScalars ℂ a
    have he : gasSum f D = p.sum :=
      funext fun x => (FormalMultilinearSeries.ofScalars_sum_eq a x).symm
    rw [he]
    intro z
    let r : ℝ≥0 := ‖z‖₊ + 1
    have hb : 0 < r := by unfold r; positivity
    have hv : (r : ENNReal) ≤ p.radius := by
      refine p.le_radius_of_summable ?_
      simpa only [p,a,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,
        Complex.norm_real,Real.norm_of_nonneg r.coe_nonneg] using (hs (r:ℂ)).norm
    have h₁ := p.hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr hb).trans_le hv)
    apply (h₁.analyticAt_of_mem _).differentiableAt
    rw [Metric.mem_eball,edist_zero_right]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < r by unfold r; simp)) hv
  · rw [gasSum,tsum_eq_single 0]
    · simp [h₀]
    intro n hn
    simp [zero_pow hn]
  · intro z
    refine (norm_tsum_le_tsum_norm (hs z).norm).trans ?_
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    refine (hs z).norm.tsum_le_tsum (fun n => ?_) (Real.summable_pow_div_factorial _)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hg n).1,norm_pow,mul_pow,
      ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (hg n).2 (by positivity)

lemma entire_gas (hf : Repulsive f) (N : ℕ) :
    Differentiable ℂ (gasSum f (cube d N)) ∧ gasSum f (cube d N) 0 = 1 ∧
      ∀ z, ‖gasSum f (cube d N) z‖ ≤ Real.exp ((N:ℝ)^d * ‖z‖) := by
  simpa only [Box.cubeVolume] using
    entire_region (D := cube d N) hf measurableSet_Icc (Box.cubeFinite d N)

def finiteShift (f : Space d → ℝ) (N n : ℕ) :=
  (-1:ℝ)^(n+1) * (n+2:ℝ) * clusterCoeff f (cube d N) (n+2)

lemma signed_limit (hf : Repulsive f) (m : ℕ) (c : Fin m → ℝ) :
    Tendsto (fun N : ℕ => hankel (finiteShift f N) m c / (N:ℝ)^d) atTop
      (𝓝 (hankel (fun n => moment f (n+1)) m c)) := by
  have ht (n : ℕ) : Tendsto (fun N : ℕ => finiteShift f N n / (N:ℝ)^d) atTop
      (𝓝 (moment f (n+1))) := by
    have h := (volumeLimit hf (n+2)).const_mul ((-1:ℝ)^(n+1) * (n+2:ℝ))
    simpa only [finiteShift,moment,mul_div_assoc,Nat.cast_add,Nat.cast_one,
      add_assoc,one_add_one_eq_two] using h
  simp only [hankel,sum_div]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  simpa only [mul_div_assoc] using (ht (i.val+j.val)).const_mul (c i * c j)

lemma reciprocal_bound {k : ℕ} {w : Fin k → ℂ} {G : ℂ → ℂ} (hd : 0 < d)
    (hf : Repulsive f) (hw : ∀ i, w i ≠ 0)
    (he : ∀ z, gasSum f (cube d N) z = G z * ∏ i, (1+w i*z)) (i : Fin k) :
    ‖w i‖ ≤ (radius f)⁻¹ := by
  have hr : 0 < radius f := inv_pos.mpr (mul_pos hf.pos (Real.exp_pos _))
  have hz : gasSum f (cube d N) (-(w i)⁻¹) = 0 := by
    rw [he,prod_eq_zero (mem_univ i),mul_zero]
    rw [mul_neg,mul_inv_cancel₀ (hw i),add_neg_cancel]
  have hv : radius f < ‖-(w i)⁻¹‖ := lt_of_not_ge fun hl =>
    (volumeExp hd hf measurableSet_Icc (Box.cubeFinite d N) _ hl).2.2.2.1 hz
  rw [norm_neg,norm_inv] at hv
  simpa using inv_anti₀ hr hv.le

end
end MayerRatios.Zeros
