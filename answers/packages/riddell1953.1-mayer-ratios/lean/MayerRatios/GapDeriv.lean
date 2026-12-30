module

public import MayerRatios.Positive
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

namespace MayerRatios.Jacobi

open Filter Topology Finset MeasureTheory
open scoped Classical NNReal
noncomputable section

/-- The pressure series with reversed sign and argument, evaluated near zero. -/
private lemma germ {f : Space 1 → ℝ} (hf : Repulsive f) :
    ∃ q : ℝ → ℝ, AnalyticAt ℝ q 0 ∧ q 0 = 0 ∧
      (∀ n : ℕ, iteratedDeriv (n+1) q 0 = (n.factorial : ℝ) * moment f n) ∧
      ∀ᶠ x in 𝓝[<] (0:ℝ), q x = -physicalPressure f (Real.log (-x)) := by
  let a := fun n : ℕ => -((-1:ℝ)^n * graphMayer f n)
  let p := FormalMultilinearSeries.ofScalars ℝ a
  have hr : 0 < radius f := inv_pos.mpr (mul_pos hf.pos (Real.exp_pos _))
  have hP (x : ℝ) (hx : 0 < x) (hx' : x ≤ radius f) :
      HasSum (fun n => graphMayer f n * x^n) (physicalPressure f (Real.log x)) := by
    simpa only [Real.exp_log hx] using pressureSeries (by simp) hf (Real.log x)
      (by rwa [Real.exp_log hx])
  have hp : 0 < p.radius := by
    let r : ℝ≥0 := ⟨radius f,hr.le⟩
    have hr' : 0 < r := hr
    refine (ENNReal.coe_pos.mpr hr').trans_le (p.le_radius_of_summable ?_)
    have h := (hP (radius f) hr le_rfl).summable.norm
    change Summable (fun n => ‖p n‖ * radius f ^ n)
    simpa only [p,a,FormalMultilinearSeries.ofScalars_norm,norm_neg,norm_mul,
      norm_pow,norm_one,one_pow,one_mul,Real.norm_of_nonneg hr.le] using h
  have ha := p.hasFPowerSeriesOnBall hp
  have he (n : ℕ) : iteratedDeriv n p.sum 0 = (n.factorial : ℝ) * a n := by
    rw [iteratedDeriv_eq_iteratedFDeriv,← ha.factorial_smul]
    simp only [p,FormalMultilinearSeries.ofScalars_apply_eq,one_pow,smul_eq_mul,
      mul_one,nsmul_eq_mul]
  refine ⟨p.sum,ha.analyticAt,?_,?_,?_⟩
  · simpa [a,graphMayer] using he 0
  · intro n
    rw [he,Nat.factorial_succ,moment]
    unfold a
    rw [pow_succ]
    push_cast
    ring
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds (neg_lt_zero.mpr hr)).filter_mono
    nhdsWithin_le_nhds] with x hx hrx
  have hx' : 0 < -x := neg_pos.mpr hx
  have hs : HasSum (fun n => a n • x^n) (-physicalPressure f (Real.log (-x))) := by
    refine (hP (-x) hx' (by linarith only [hrx])).neg.congr_fun ?_
    intro n
    simp only [a,smul_eq_mul,neg_mul]
    ring
  exact (FormalMultilinearSeries.ofScalars_sum_eq a x).trans hs.tsum_eq

private def factor (q : ℝ → ℝ) (r x : ℝ) := Real.exp (r*q x)

private lemma analytic_factor {q : ℝ → ℝ} (hq : AnalyticAt ℝ q 0) (r : ℝ) :
    AnalyticAt ℝ (factor q r) 0 :=
  ((analyticAt_const (v := r)).fun_mul hq).rexp'

private lemma factor_deriv {q : ℝ → ℝ} (hq : AnalyticAt ℝ q 0) (r : ℝ) (n : ℕ) :
    iteratedDeriv (n+1) (factor q r) 0 =
      r * ∑ j ∈ range (n+1), (n.choose j : ℝ) * iteratedDeriv (j+1) q 0 *
        iteratedDeriv (n-j) (factor q r) 0 := by
  have he : deriv (factor q r) =ᶠ[𝓝 0] (fun x => r * (deriv q x * factor q r x)) := by
    filter_upwards [hq.eventually_analyticAt] with x hx
    have hd := (hx.differentiableAt.hasDerivAt.const_mul r).exp
    unfold factor
    rw [hd.deriv]
    ring
  rw [iteratedDeriv_succ',he.iteratedDeriv_eq n,
    iteratedDeriv_const_mul_field r (fun x => deriv q x * factor q r x),
    iteratedDeriv_fun_mul hq.deriv.contDiffAt (analytic_factor hq r).contDiffAt]
  simp only [iteratedDeriv_succ']

private lemma monomial {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    iteratedDeriv (n+1) (fun x => x * g x) 0 = (n+1:ℝ) * iteratedDeriv n g 0 := by
  rw [iteratedDeriv_fun_mul (f := fun x => x) contDiffAt_id hg.contDiffAt,
    sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · simp [iteratedDeriv_fun_id_zero]
  intro j _ hj
  simp [iteratedDeriv_fun_id_zero,hj]

/-- Exponential generating coefficients from the analytic pressure identity. -/
theorem gap_derivatives (b : ℝ) (hf : Repulsive (shell b))
    (hP : ∀ t : ℝ, let P := physicalPressure (shell b) t
      P = Real.exp t * (Real.exp (-3*P) + Real.exp (-6*P) - Real.exp (-b*P))) :
    let u := fun n => (n.factorial : ℝ) * moment (shell b) n
    ∃ D : ℝ → ℕ → ℝ, (∀ r, D r 0 = 1) ∧
      (∀ r n, D r (n+1) = r * ∑ j ∈ range (n+1), (n.choose j : ℝ) * u j * D r (n-j)) ∧
      ∀ n, u n = (n+1:ℝ) * (D 3 n + D 6 n - D b n) := by
  intro u
  obtain ⟨q,hq,h₀,hd,hneg⟩ := germ hf
  have hf' := analytic_factor hq
  have hg := ((hf' 3).fun_add (hf' 6)).fun_sub (hf' b)
  have he : q =ᶠ[𝓝 0] (fun x => x * (factor q 3 x + factor q 6 x - factor q b x)) := by
    apply (hq.frequently_eq_iff_eventually_eq (analyticAt_id.fun_mul hg)).mp
    refine Frequently.filter_mono ?_ (nhdsLT_le_nhdsNE 0)
    apply Eventually.frequently
    filter_upwards [hneg,self_mem_nhdsWithin] with x hx hx'
    have hp := hP (Real.log (-x))
    dsimp only at hp
    rw [Real.exp_log (neg_pos.mpr hx')] at hp
    simp only [factor,hx,mul_neg,neg_mul] at hp ⊢
    exact neg_eq_iff_eq_neg.mpr hp
  refine ⟨fun r n => iteratedDeriv n (factor q r) 0,?_,?_,?_⟩
  · intro r
    simp [factor,h₀]
  · intro r n
    simp only [factor_deriv hq r n,hd,u]
  · intro n
    change (n.factorial:ℝ) * moment (shell b) n = _
    rw [← hd,he.iteratedDeriv_eq (n+1),monomial hg,
      iteratedDeriv_fun_sub ((hf' 3).fun_add (hf' 6)).contDiffAt (hf' b).contDiffAt,
      iteratedDeriv_fun_add (hf' 3).contDiffAt (hf' 6).contDiffAt]

end
end MayerRatios.Jacobi
