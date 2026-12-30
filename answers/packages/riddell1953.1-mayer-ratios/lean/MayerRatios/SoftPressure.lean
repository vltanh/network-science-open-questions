module

public import MayerRatios.SoftVolume
public import MayerRatios.SoftRenew
public import MayerRatios.SoftSum

@[expose] public section

namespace MayerRatios.Soft

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Slit Jacobi

variable {f : Space 1 → ℝ} {p : ℝ → ℝ} {s : ℂ} {r M b q : ℝ}

/-- Equation `eq:softpole`, coefficient form. -/
theorem renew (hf : Law f) (hp : State f p) (hr : 0 < r) (n : ℕ) :
    (walk f r (n+1) p : ℂ) = (r:ℂ)⁻¹ * walk f r n (gap f) -
      ∑ j ∈ range (n+1), corr f r j p * walk f r (n-j) (gap f) := by
  induction n generalizing p with
  | zero =>
    rw [← Renewal.integrate hf hp hr,walk,← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ici
    intro y _
    rw [Renewal.residual,zero_add,sum_range_one]
    simp only [Renewal.charge,Renewal.cost,tsub_zero,walk,
      Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_one]
    ring
  | succ n ih =>
    rw [← Renewal.integrate hf hp hr,walk,← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ici fun y hy =>
      Renewal.action (r := r) (n := n) hf hp (fun _ => ih) y hy

/-- Summing the coefficient recurrence against the activity. -/
lemma pole (hf : Law f) {z U : ℂ} (hr : 0 < r)
    (hu : HasSum (fun n => (walk f r n (gap f) : ℂ) * z^n) U)
    (hc : Summable (fun n => corr f r n (gap f) * z^n)) :
    ((r:ℂ) - z * kernel f r z) * U = r := by
  let B (n : ℕ) := corr f r n (gap f) * z^n
  let W (n : ℕ) := (walk f r n (gap f) : ℂ) * z^n
  have htail : HasSum (fun n => W (n+1)) (U-1) := by
    simpa only [W,sum_range_one,walk,Complex.ofReal_one,pow_zero,one_mul] using
      ((hasSum_nat_add_iff' 1).mpr hu)
  have hx : (r:ℂ)⁻¹ * z * U - (U-1) = z * ((∑' n, B n) * U) := by
    calc
      _ = ∑' n, ((r:ℂ)⁻¹*z * W n - W (n+1)) :=
        ((hu.mul_left ((r:ℂ)⁻¹*z)).sub htail).tsum_eq.symm
      _ = z * ((∑' n, B n) * (∑' n, W n)) := by
        rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hc.norm hu.summable.norm,← tsum_mul_left]
        refine tsum_congr fun n => ?_
        dsimp only [W,B]
        rw [renew hf (gap_state hf) hr,sub_mul,pow_succ,sub_sub_eq_add_sub,
          Finset.sum_mul,Finset.mul_sum]
        have he : (∑ j ∈ range (n+1), (corr f r j (gap f) * walk f r (n-j) (gap f)) *
            (z^n*z)) = z * (∑ j ∈ range (n+1),
            corr f r j (gap f) * z^j * (walk f r (n-j) (gap f) * z^(n-j))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          have h : z^j * z^(n-j) = z^n := by
            rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]
          linear_combination -z * corr f r j (gap f) * (walk f r (n-j) (gap f) : ℂ) * h
        rw [he,Finset.mul_sum]
        ring
      _ = _ := by rw [show (∑' n, W n) = U from hu.tsum_eq]
  change ((r:ℂ)-z*(1-r*∑' n, B n))*U = _
  have hr₀ : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  field_simp at hx
  linear_combination -hx

/-- The pressure equation `eq:softidentity` throughout the controlled real interval. -/
theorem identity (hf : Law f) {ε : ℝ} (hc : Control b M ε f) {z : ℝ} (hz : 0 < z)
    (hm : z < M) :
    let P := physicalPressure f (Real.log z)
    0 < P ∧ (P:ℂ) = z * kernel f P z := by
  let t := Real.log z
  let P := physicalPressure f t
  let U (r : ℝ) := r^2 / Real.exp t * SumLaw.transform f t r
  have he : Real.exp t = z := Real.exp_log hz
  have hp := strictlyPositive hf t
  have hP : P < M := (((thermodynamic (by decide) hf.toRepulsive).2.1 t).2.trans_eq he).trans_lt hm
  have hn : ‖(z:ℂ)‖ ≤ M := by rw [Complex.norm_real,Real.norm_of_nonneg hz.le]; exact hm.le
  have hlo : ‖(P:ℂ)‖ ≤ M := by rw [Complex.norm_real,Real.norm_of_nonneg hp.le]; exact hP.le
  have hu : Tendsto U (𝓝[>] P) atTop := SumLaw.divergence hf t
  let W (r : ℝ) := (r:ℂ) - z * kernel f r z
  have hW : Tendsto W (𝓝[>] P) (𝓝 (W P)) := by
    have hv : Tendsto Complex.ofReal (𝓝[>] P) (𝓝 (P:ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt
    exact hv.sub (tendsto_const_nhds.mul
      ((hc.along (fun _ => z) _ hlo hn analyticAt_const).continuousAt.tendsto.comp hv))
  have hr : Tendsto (fun r : ℝ => (↑(r / U r) : ℂ)) (𝓝[>] P) (𝓝 0) := by
    have h₀ : Tendsto id (𝓝[>] P) (𝓝 P) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa [Function.comp_def] using
      ((Complex.continuous_ofReal.tendsto _).comp (h₀.div_atTop hu))
  refine ⟨hp,sub_eq_zero.mp (tendsto_nhds_unique hW (hr.congr' ?_))⟩
  filter_upwards [Ioo_mem_nhdsGT hP, hu.eventually (eventually_gt_atTop 0)] with r hr hU
  have hr' := hp.trans hr.1
  have hnr : ‖(r:ℂ)‖ ≤ M := by rw [Complex.norm_real,Real.norm_of_nonneg hr'.le]; exact hr.2.le
  have hw : HasSum (fun n => (walk f r n (gap f) : ℂ) * (z:ℂ)^n) (U r : ℂ) := by
    have h : HasSum _ (U r) := SumLaw.laplace (t := t) hf hr.1
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow,he] using Complex.hasSum_ofReal.mpr h
  rw [Complex.ofReal_div,div_eq_iff (Complex.ofReal_ne_zero.mpr hU.ne')]
  exact (pole hf hr' hw (hc.series _ _ hnr hn)).symm

end
end MayerRatios.Soft
