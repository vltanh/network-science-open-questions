module

public import MayerRatios.RodsLimit
public import MayerRatios.FiniteBulk
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace MayerRatios.Rods

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open scoped NNReal ComplexConjugate
open Concave

variable {μ : Measure Axis} [IsFiniteMeasure μ] {τ : Measure ℝ}

lemma power_entire {c : ℕ → ℝ} {V : ℝ} (hb : ∀ n, 0 ≤ c n ∧ c n ≤ V^n / n.factorial) :
    Differentiable ℂ (fun z : ℂ => ∑' n, (c n : ℂ) * z^n) := by
  let a := fun n => (c n : ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have he : (fun z : ℂ => ∑' n, (c n : ℂ) * z^n) = p.sum :=
    funext fun x => (FormalMultilinearSeries.ofScalars_sum_eq a x).symm
  rw [he]
  intro z
  let r : ℝ≥0 := ‖z‖₊ + 1
  have hr : 0 < r := by unfold r; positivity
  have hv : (r : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_summable ?_
    simpa only [p,a,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_of_nonneg r.coe_nonneg] using
      (Finite.gas_summable _ _ hb (r:ℂ)).norm
  have h₁ := p.hasFPowerSeriesOnBall ((ENNReal.coe_pos.mpr hr).trans_le hv)
  apply (h₁.analyticAt_of_mem _).differentiableAt
  rw [Metric.mem_eball,edist_zero_right]
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖z‖₊ < r by unfold r; simp)) hv

def stepSum (μ : Measure Axis) (τ : Measure ℝ) (s : Option ℝ) (m : ℕ) (z : ℂ) :=
  partition μ m (Mesh.weight τ 0 m) (point m) z (cutoff m s)

lemma power_bound (ht : Thresholds 1 τ) (hl : IntervalLaw τ) (s : Option ℝ) (n : ℕ) :
    0 ≤ coefficient μ τ s n ∧
      coefficient μ τ s n ≤ μ.real Set.univ ^ n / n.factorial := by
  obtain ⟨h,hb⟩ := coefficientLimit (μ := μ) ht hl s n
  refine isClosed_Icc.mem_of_tendsto h ?_
  exact (eventually_gt_atTop 0).mono fun m hm => hb m hm

lemma step_entire (ht : Thresholds 1 τ) (hl : IntervalLaw τ) (s : Option ℝ)
    {m : ℕ} (hm : 0 < m) : Differentiable ℂ (stepSum μ τ s m) :=
  power_entire (V := μ.real Set.univ) fun n => (coefficientLimit ht hl s n).2 m hm

/-- Local uniform convergence follows from the same exponential majorant for every mesh. -/
lemma sumLimit (ht : Thresholds 1 τ) (hl : IntervalLaw τ) (s : Option ℝ) (z : ℂ) :
    Tendsto (fun x : ℕ × ℂ => stepSum μ τ s x.1 x.2)
      (atTop ×ˢ 𝓝 z) (𝓝 (grand μ τ s z)) := by
  let A (m n : ℕ) := discrete μ m (Mesh.weight τ 0 m) (point m) (cutoff m s) n
  let M := ‖z‖ + 1
  have hv : ∀ᶠ w in 𝓝 z, ‖w‖ ≤ M :=
    ((continuous_norm.tendsto z).eventually_lt_const (lt_add_one _)).mono fun _ h => h.le
  refine tendsto_tsum_of_dominated_convergence
    (f := fun x : ℕ × ℂ => fun n => (A x.1 n : ℂ) * x.2^n)
    (Real.summable_pow_div_factorial (μ.real Set.univ * M)) (fun n => ?_) ?_
  · exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((coefficientLimit (μ := μ) ht hl s n).1.comp tendsto_fst)).mul (tendsto_snd.pow n)
  filter_upwards [(eventually_gt_atTop (0:ℕ)).prod_mk hv] with x hx
  intro n
  obtain ⟨ha,hb⟩ := (coefficientLimit (μ := μ) ht hl s n).2 x.1 hx.1
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha,norm_pow,mul_pow,← div_mul_eq_mul_div]
  exact mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) hx.2 n) (by positivity) (ha.trans hb)

lemma sumValue (ht : Thresholds 1 τ) (hl : IntervalLaw τ) (s : Option ℝ) (z : ℂ) :
    Tendsto (fun m => stepSum μ τ s m z) atTop (𝓝 (grand μ τ s z)) := by
    have h : Tendsto (fun n : ℕ => (n,z)) atTop (atTop ×ˢ 𝓝 z) :=
      tendsto_id.prodMk tendsto_const_nhds
    have hx := (sumLimit (μ := μ) ht hl s z).comp h
    simpa only [Function.comp_def] using hx

lemma firstCoeff (μ : Measure Axis) [IsFiniteMeasure μ] (τ : Measure ℝ) (s : Option ℝ) :
    coefficient μ τ s 0 = 1 := by
  have hb (X : Fin 0 → Axis) : boltzmann (thresholdGas τ) X = 1 := by
    unfold boltzmann
    exact prod_eq_one fun e _ => Fin.elim0 e.out.1
  simp [coefficient,hb,integral_const,measureReal_def]

lemma grand_one (μ : Measure Axis) [IsFiniteMeasure μ] (τ : Measure ℝ) (s : Option ℝ) :
    grand μ τ s 0 = 1 := by
  rw [grand,tsum_eq_single 0]
  · simp [firstCoeff]
  exact fun n hn => by simp [zero_pow hn]

lemma grand_pos (ht : Thresholds 1 τ) (hl : IntervalLaw τ) (s : Option ℝ)
    {z : ℂ} (hz : z.im = 0) (hp : 0 ≤ z.re) : 1 ≤ (grand μ τ s z).re := by
  have h := Finite.gas_summable _ _ (power_bound (μ := μ) ht hl s) z
  rw [grand,Complex.re_tsum h]
  have he (n : ℕ) :
      ((coefficient μ τ s n : ℂ)*z^n).re = coefficient μ τ s n * z.re ^ n := by
    conv_lhs => rw [show z = (z.re:ℂ) from Complex.ext rfl hz]
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.ofReal_re]
  have ha (n : ℕ) : 0 ≤ ((coefficient μ τ s n : ℂ)*z^n).re := by
    rw [he]
    exact mul_nonneg (power_bound ht hl s n).1 (pow_nonneg hp _)
  have h' := (Complex.reCLM.hasSum h.hasSum).summable
  have h₀ := h'.le_tsum 0 (fun i _ => ha i)
  simpa only [Complex.reCLM_apply,Function.comp_apply,he,firstCoeff,pow_zero,mul_one,Complex.ofReal_re] using h₀

end
end MayerRatios.Rods
