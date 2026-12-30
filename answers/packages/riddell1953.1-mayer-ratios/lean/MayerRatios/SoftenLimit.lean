module

public import MayerRatios.SoftenCoefficient

@[expose] public section

namespace MayerRatios.Soft

open Finset Filter Topology MeasureTheory MayerRatios.Tree
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ}

private def envelope (n : ℕ) : ℝ :=
  2 * ((1 + Real.log (n+1:ℝ) / Real.log (3/2)) *
    (6 * Real.log (n+1:ℝ) + 5)) / (n+1:ℝ)

private lemma envelope_zero : Tendsto envelope atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (Real.sqrt (n+1:ℝ))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
  have h' := ((h.add (Quant.logScale.div_const (Real.log (3/2)))).mul
    ((Quant.logScale.const_mul 6).add (h.const_mul 5))).const_mul 2
  simp only [zero_div,mul_zero,add_zero] at h'
  refine h'.congr fun n => ?_
  have he : (n+1:ℝ) = Real.sqrt (n+1:ℝ)^2 := (Real.sq_sqrt (by positivity)).symm
  unfold envelope
  conv_rhs => enter [2]; rw [he]
  ring

private lemma log_distance (hd : 0 < d) (hf : Repulsive f) {n : ℕ} (hn : 1 ≤ n) :
    dist (Real.log (growth f)) (Real.log (rooted f n) / n) ≤ envelope n := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := zero_lt_one.trans_le h₁
  obtain ⟨_,_,hu,_,hl⟩ := growthBounds hd hf
  have h₀ := Real.log_le_log (zero_lt_one.trans_le (hu n).1) (hu n).2
  rw [Real.log_pow] at h₀
  have h := hl n hn
  have hc : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  let L := Real.log (n+1:ℝ)
  have hL : 0 ≤ L := Real.log_nonneg (by simp)
  have hl' : Real.log n ≤ L := Real.log_le_log hp (by simp)
  have h₂ := h.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (div_le_div_of_nonneg_right hl' hc.le) 1) (by positivity))
  have h₃ := mul_le_mul_of_nonneg_right (by linarith : (n:ℝ)+1 ≤ 2*n)
    (by positivity : 0 ≤ (1+L/Real.log (3/2))*(6*L+5))
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr
    ((div_le_iff₀ hp).mpr (by linarith only [h₀]))),envelope]
  rw [← mul_div_cancel_right₀ (Real.log (growth f)) hp.ne',← sub_div,
    div_le_div_iff₀ hp (by positivity)]
  unfold L at *
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (n:ℝ)+1)]

/-- The coefficient approximation to log growth converges uniformly over amplitudes. -/
lemma growth_continuous (hd : 0 < d) (hf : Repulsive f) :
    ContinuousOn (fun a : ℝ => growth (fun x => a * f x)) (Set.Ioc 0 1) := by
  let F := fun (n : ℕ) (a : ℝ) => Real.log (rooted (fun x => a * f x) n) / n
  have h : TendstoUniformlyOn F (fun a => Real.log (growth (fun x => a * f x)))
      atTop (Set.Ioc 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [eventually_ge_atTop 1,envelope_zero.eventually (eventually_lt_nhds hε)]
      with n hn he
    exact fun a ha => (log_distance hd (scaled hf ha) hn).trans_lt he
  have hc (n : ℕ) : ContinuousOn (F n) (Set.Ioc 0 1) :=
    ((coefficient_continuous hf n).log (fun a ha =>
      (zero_lt_one.trans_le ((growthBounds hd (scaled hf ha)).2.2.1 n).1).ne')).div_const _
  refine (h.continuousOn (Eventually.of_forall hc).frequently).rexp.congr (fun a _ => ?_)
  exact (Real.exp_log (Real.exp_pos _)).symm

end
end MayerRatios.Soft
