module

public import MayerRatios.ValueSeries
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

namespace MayerRatios.CircleSingular

open Filter Topology Finset
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {P : ℂ → ℂ}

/-- Physical negative activity for a given normalized positive argument. -/
def ray (f : Space d → ℝ) (x : ℝ) : ℂ := ((-x / mass f : ℝ) : ℂ)

def scaled (f : Space d → ℝ) (P : ℂ → ℂ) (x : ℝ) : ℝ :=
  -mass f * (P (ray f x)).re

lemma endpoint (f : Space d → ℝ) :
    ray f (growth f)⁻¹ = -(radius f : ℂ) := by
  rw [ray,radius,neg_div,div_eq_mul_inv,mul_inv_rev,Complex.ofReal_neg]

lemma analytic_ray (f : Space d → ℝ) (x : ℝ) : AnalyticAt ℝ (ray f) x := by
  have h : AnalyticAt ℝ (fun y : ℝ => -y / mass f) x := analyticAt_id.neg.div_const
  exact (Complex.ofRealCLM.analyticAt _).comp h

lemma analytic_scaled (h : AnalyticAt ℂ P (-(radius f : ℂ))) :
    AnalyticAt ℝ (scaled f P) (growth f)⁻¹ := by
  rw [← endpoint] at h
  have hP := (h.restrictScalars (𝕜 := ℝ)).comp (analytic_ray f _)
  exact (analyticAt_const (v := -mass f)).mul ((Complex.reCLM.analyticAt _).comp hP)

lemma ray_interior (hf : Repulsive f) {x : ℝ} (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    ray f x ∈ Metric.ball (0:ℂ) (radius f) := by
  have hm : 0 < mass f := hf.pos
  rw [Metric.mem_ball,dist_zero_right,ray,neg_div,Complex.ofReal_neg,norm_neg,
    Complex.norm_of_nonneg (div_nonneg hx hm.le),radius,mul_inv_rev,← div_eq_mul_inv]
  exact div_lt_div_of_pos_right hr hm

lemma approach (hf : Repulsive f) :
    Tendsto (ray f) (𝓝[<] (growth f)⁻¹)
      (𝓝[Metric.ball (0:ℂ) (radius f)] (-(radius f : ℂ))) := by
  have hr : 0 < (growth f)⁻¹ := inv_pos.mpr (Real.exp_pos _)
  rw [← endpoint,tendsto_nhdsWithin_iff]
  refine ⟨(analytic_ray f _).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [Ico_mem_nhdsLT hr] with x hx
  exact ray_interior hf hx.1 hx.2

private lemma coefficient (hf : Repulsive f) (x : ℝ) (n : ℕ) :
    rooted f n * x^(n+1) / (n+1:ℝ) / (-mass f) =
      mayer f (n+1) * (-x/mass f)^(n+1) := by
  have hm : 0 < mass f := hf.pos
  have he : -mass f * (-x/mass f) = x := by field_simp
  rw [mayer,pow_succ x,pow_succ (-x/mass f)]
  have hp : (-mass f)^n * (-x/mass f)^n = x^n := by rw [← mul_pow,he]
  field_simp
  linear_combination rooted f n * x * hp

lemma series (hd : 0 < d) (hf : Repulsive f) {x : ℝ} (hx : 0 ≤ x) (hr : x < (growth f)⁻¹) :
    -mass f * (∑' n, (mayer f n : ℂ) * (ray f x)^n).re = edgePressure (rooted f) x := by
  have hs : HasSum (fun n => mayer f n * (-x/mass f)^n)
      (edgePressure (rooted f) x / (-mass f)) := by
    rw [← hasSum_nat_add_iff' 1,sum_range_one,mayer,zero_mul,sub_zero]
    exact ((Value.inside_sum hd hf hx hr.le).hasSum.div_const _).congr_fun
      fun n => (coefficient hf x n).symm
  simp only [ray,← Complex.ofReal_pow,← Complex.ofReal_mul,← Complex.ofReal_tsum,Complex.ofReal_re,
    hs.tsum_eq]
  exact mul_div_cancel₀ _ (neg_ne_zero.mpr (show 0 < mass f from hf.pos).ne')

end
end MayerRatios.CircleSingular
