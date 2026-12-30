module

public import MayerRatios.BarrierDefs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

namespace MayerRatios.Barrier.Over

open Filter Topology Finset MeasureTheory Complex Metric
open scoped Classical ComplexConjugate
noncomputable section

/-- Denominator in the reciprocal pressure coordinates near a high barrier. -/
def D (h : ℝ) (w : ℂ) := exp (-w) + exp (-(1+(h:ℂ))*w)

def A (h : ℝ) (w : ℂ) := exp (-w) + (1+(h:ℂ)) * exp (-(1+(h:ℂ))*w)

def g (h : ℝ) (t w : ℂ) := (1+t*w) / D h w

def chart (h : ℝ) (x : ℂ × ℂ) := (x.1, g h x.1 x.2)

lemma D_zero (h : ℝ) : D h 0 = 2 := by norm_num [D]

lemma D_zero_ne (h : ℝ) : D h 0 ≠ 0 := by rw [D_zero]; norm_num

lemma A_zero (h : ℝ) : A h 0 = 2+(h:ℂ) := by
  simp [A]
  ring

lemma chart_zero (h : ℝ) : chart h 0 = (0,1/2) := by simp [chart,g,D_zero]

lemma D_analytic (h : ℝ) (w : ℂ) : AnalyticAt ℂ (D h) w := by
  unfold D
  fun_prop

lemma D_deriv (h : ℝ) (w : ℂ) : HasDerivAt (D h) (-A h w) w := by
  have hw := hasDerivAt_id' w
  refine (hw.neg.cexp.add (hw.const_mul (-(1+(h:ℂ)))).cexp).congr_deriv ?_
  simp only [A, Pi.neg_apply]
  ring

lemma chart_analytic (h : ℝ) : AnalyticAt ℂ (chart h) 0 := by
  unfold chart g
  refine analyticAt_fst.prod (AnalyticAt.fun_div (by fun_prop) ?_ (D_zero_ne h))
  exact (D_analytic h 0).comp (x := (0 : ℂ × ℂ)) (f := Prod.snd) analyticAt_snd

lemma slope_ne {h : ℝ} (hh : 0 < h) : (2+(h:ℂ))/4 ≠ 0 := by
  have hn : 2+(h:ℂ) ≠ 0 := by exact_mod_cast (show (2:ℝ)+h ≠ 0 by positivity)
  exact div_ne_zero hn (by norm_num)

def linearPart {h : ℝ} (hh : 0 < h) : (ℂ × ℂ) ≃L[ℂ] (ℂ × ℂ) :=
  (ContinuousLinearEquiv.refl ℂ ℂ).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℂ (.mk0 _ (slope_ne hh)))

lemma chart_linear {h : ℝ} (hh : 0 < h) :
    fderiv ℂ (chart h) 0 = (linearPart hh).toContinuousLinearMap := by
  have hx := hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ))
  have hy := hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : ℂ × ℂ))
  have hd := (D_deriv h 0).comp_hasFDerivAt_of_eq _ hy rfl
  have hdiv := (hasDerivAt_inv (D_zero_ne h)).comp_hasFDerivAt_of_eq _ hd rfl
  have hf := hx.prodMk (((hx.fun_mul hy).const_add 1).fun_mul hdiv)
  unfold chart g
  simp only [div_eq_mul_inv]
  refine hf.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [linearPart, D_zero, A_zero, Prod.map]
  ring

lemma chart_conj (h : ℝ) (x : ℂ × ℂ) :
    chart h (conj x.1, conj x.2) = (conj (chart h x).1, conj (chart h x).2) := by
  simp [chart, g, D, ← Complex.exp_conj]

/-- A scaled pressure branch on the indicated point of the parameter space. -/
def Branch (h : ℝ) (W : ℂ × ℂ → ℂ) (q : ℂ × ℂ) : Prop :=
  AnalyticAt ℂ W q ∧ ‖W q‖ < 1 ∧ D h (W q) ≠ 0 ∧
    g h q.1 (W q) = q.2 ∧ (q.1.im = 0 → q.2.im = 0 → (W q).im = 0)

lemma right_conjugate {h : ℝ} {R : ℂ × ℂ → ℂ × ℂ}
    (hl : ∀ᶠ x in 𝓝 0, R (chart h x) = x)
    (hr : ∀ᶠ q in 𝓝 (chart h 0), chart h (R q) = q)
    (ht : Tendsto R (𝓝 (chart h 0)) (𝓝 0)) :
    ∀ᶠ q in 𝓝 (chart h 0), q.1.im = 0 → q.2.im = 0 → (R q).2.im = 0 := by
  have hc : Tendsto (fun x : ℂ × ℂ => (conj x.1,conj x.2)) (𝓝 0) (𝓝 0) := by
    simpa using! (show Continuous (fun x : ℂ × ℂ => (conj x.1,conj x.2)) by
      fun_prop).tendsto 0
  filter_upwards [(hc.comp ht).eventually hl,hr] with q hq he
  intro h₁ h₂
  change R (chart h (conj (R q).1,conj (R q).2)) = _ at hq
  rw [chart_conj, he, conj_eq_iff_im.mpr h₁, conj_eq_iff_im.mpr h₂] at hq
  exact conj_eq_iff_im.mp (congrArg Prod.snd hq.symm)

lemma inverse {h : ℝ} (hh : 0 < h) :
    ∃ W : ℂ × ℂ → ℂ, (∀ᶠ w in 𝓝 0, W (0,g h 0 w) = w) ∧
      ∀ᶠ q in 𝓝 ((0,1/2) : ℂ × ℂ), Branch h W q := by
  have hf := (chart_analytic h).hasStrictFDerivAt
  rw [chart_linear hh] at hf
  let R := hf.localInverse (chart h) (linearPart hh) 0
  have ha : AnalyticAt ℂ R (chart h 0) :=
    (hf.toOpenPartialHomeomorph (chart h)).analyticAt_symm'
      hf.mem_toOpenPartialHomeomorph_source (chart_analytic h) (chart_linear hh)
  have hl : ∀ᶠ x in 𝓝 0, R (chart h x) = x := hf.eventually_left_inverse
  have hr : ∀ᶠ q in 𝓝 (chart h 0), chart h (R q) = q := hf.eventually_right_inverse
  have ht : Tendsto R (𝓝 (chart h 0)) (𝓝 0) := hf.localInverse_tendsto
  let W : ℂ × ℂ → ℂ := fun q => (R q).2
  refine ⟨W,?_,?_⟩
  · have hc : Tendsto (fun w : ℂ => ((0:ℂ),w)) (𝓝 0) (𝓝 0) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact (hc.eventually hl).mono fun _ hq => congrArg Prod.snd hq
  rw [← chart_zero h]
  have hwa : AnalyticAt ℂ W (chart h 0) := analyticAt_snd.comp ha
  have hwt : Tendsto W (𝓝 (chart h 0)) (𝓝 0) :=
    (continuous_snd.tendsto (0:ℂ × ℂ)).comp ht
  have hd := ((D_analytic h 0).continuousAt.tendsto.comp hwt).eventually_ne (D_zero_ne h)
  have hb : ∀ᶠ q in 𝓝 (chart h 0), ‖W q‖ < 1 :=
    hwt.norm.eventually (gt_mem_nhds (by simp))
  filter_upwards [hwa.eventually_analyticAt,hb,hd,hr,right_conjugate hl hr ht]
    with q hq hnorm hne he hc
  refine ⟨hq,hnorm,hne,?_,hc⟩
  have h₁ := congrArg Prod.fst he
  change (R q).1 = q.1 at h₁
  rw [← h₁]
  exact congrArg Prod.snd he

lemma common_disk {h ε : ℝ} (hh : 0 < h) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ r < ε*(1/2-r) ∧
      ∃ W : ℂ × ℂ → ℂ, (∀ᶠ w in 𝓝 0, W (0,g h 0 w) = w) ∧
        ∀ {t z : ℂ}, ‖t‖ < r → z ∈ ball (1/2 : ℂ) r → Branch h W (t,z) := by
  obtain ⟨W,hL,hR⟩ := inverse hh
  obtain ⟨d,hd,hb⟩ := Metric.eventually_nhds_iff.mp hR
  have hs : ∀ᶠ r : ℝ in 𝓝 0, r < ε*(1/2-r) :=
    (continuousAt_id.eventually_lt
      (show ContinuousAt (fun r : ℝ => ε*(1/2-r)) 0 by fun_prop) (by simp; positivity))
  have hsel : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < d ∧ r < 1/2 ∧ r < ε*(1/2-r) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hd),
      nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      hs.filter_mono nhdsWithin_le_nhds] with r h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  obtain ⟨r,hr,hrd,hrh,hrε⟩ := hsel.exists
  refine ⟨r,hr,hrh,hrε,W,hL,fun ht hz => hb ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨by simpa [dist_zero_right] using ht.trans hrd, (mem_ball.mp hz).trans hrd⟩

end
end MayerRatios.Barrier.Over
