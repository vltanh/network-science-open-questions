module

public import MayerRatios.Nonreal
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

namespace MayerRatios.Slit

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Jacobi
variable {b x y : ℝ}

def factor (b : ℝ) (s : ℂ) :=
  Complex.exp (-3*s) + Complex.exp (-6*s) - Complex.exp (-(b:ℂ)*s)

def change (b : ℝ) (s : ℂ) := s / factor b s

lemma factor_real (b y : ℝ) : factor b y = (numerator b y : ℂ) := by
  unfold factor numerator
  push_cast
  rfl

lemma factor_deriv (b y : ℝ) : HasDerivAt (factor b)
    ((-3*Real.exp (-3*y) + -6*Real.exp (-6*y) + b*Real.exp (-b*y) : ℝ) : ℂ) y := by
  have hd (c : ℂ) := ((hasDerivAt_id' (y:ℂ)).const_mul (-c)).cexp
  refine (((hd 3).add (hd 6)).sub (hd b)).congr_deriv ?_
  push_cast
  ring

lemma positive_change (hb : 3 ≤ b) (hy : 0 < y) :
    0 < numerator b y - y*(-3*Real.exp (-3*y) + -6*Real.exp (-6*y) + b*Real.exp (-b*y)) := by
  have hl : (1+b*y)*Real.exp (-b*y) ≤ (1+3*y)*Real.exp (-3*y) := by
    have he : 1+b*y ≤ (1+3*y)*Real.exp (b*y-3*y) := by
      nlinarith only [Real.add_one_le_exp (b*y-3*y), mul_le_mul_of_nonneg_left
        (Real.add_one_le_exp (b*y-3*y)) hy.le,mul_nonneg hy.le (mul_nonneg (sub_nonneg.mpr hb) hy.le)]
    have hh := mul_le_mul_of_nonneg_right he (Real.exp_pos (-b*y)).le
    rwa [mul_assoc,← Real.exp_add,show b*y-3*y+ -b*y = -3*y by ring] at hh
  unfold numerator
  nlinarith only [hl,Real.exp_pos (-6*y),mul_pos hy (Real.exp_pos (-6*y))]

lemma analytic_factor (b : ℝ) (s : ℂ) : AnalyticAt ℂ (factor b) s :=
  ((analyticAt_const.mul analyticAt_id).cexp.add
    (analyticAt_const.mul analyticAt_id).cexp).sub (analyticAt_const.mul analyticAt_id).cexp

lemma local_change (hb : 3 ≤ b) (hy : 0 < y) (hn : numerator b y ≠ 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A (change b y) ∧
      ∀ᶠ w in 𝓝 (y:ℂ), A (change b w) = w := by
  have hu : factor b y ≠ 0 := by rwa [factor_real,Complex.ofReal_ne_zero]
  have ha : AnalyticAt ℂ (change b) y := analyticAt_id.div (analytic_factor b y) hu
  have hd : deriv (change b) y ≠ 0 := by
    have hd' := (hasDerivAt_id' (y:ℂ)).div (factor_deriv b y) hu
    rw [show deriv (change b) y = _ from hd'.deriv]
    apply div_ne_zero _ (pow_ne_zero _ hu)
    rw [one_mul,factor_real,← Complex.ofReal_mul,← Complex.ofReal_sub,Complex.ofReal_ne_zero]
    exact (positive_change hb hy).ne'
  exact ⟨_,ha.analyticAt_localInverse hd,ha.hasStrictDerivAt.eventually_left_inverse hd⟩

def ray (b x : ℝ) := physicalPressure (shell b) (Real.log x)

lemma ray_eq (hb : b ∈ Set.Icc (3:ℝ) 6) (hx : 0 < x) :
    0 < ray b x ∧ numerator b (ray b x) ≠ 0 ∧ change b (ray b x) = x := by
  have he : ray b x = x * numerator b (ray b x) := by
    simpa only [Real.exp_log hx] using! (shellPressure b hb).2 (Real.log x)
  have hp : 0 < ray b x := by
    have hh := ((thermodynamic (by decide) (gas_shell b)).2.1 (Real.log x)).1
    refine lt_of_le_of_ne hh ?_
    intro h
    simp [← h,numerator] at he
    exact hx.ne he
  have hn : numerator b (ray b x) ≠ 0 := fun h => hp.ne' (by simpa only [h,mul_zero] using he)
  refine ⟨hp,hn,?_⟩
  rw [change,factor_real,div_eq_iff (Complex.ofReal_ne_zero.mpr hn),← Complex.ofReal_mul]
  exact congrArg Complex.ofReal he

lemma physical_germ (hb : b ∈ Set.Icc (3:ℝ) 6) (x : ℝ) (hx : 0 < x) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A x ∧ ∀ᶠ y : ℝ in 𝓝 x, A y = (ray b y : ℂ) := by
  obtain ⟨hp,hn,he⟩ := ray_eq hb hx
  obtain ⟨A,ha,hl⟩ := local_change hb.1 hp hn
  rw [he] at ha
  have hc : Continuous (physicalPressure (shell b)) := continuousOn_univ.mp
    ((thermodynamic (by decide) (gas_shell b)).2.2.continuousOn isOpen_univ)
  have ht : ContinuousAt (fun y : ℝ => (ray b y : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp
      (hc.continuousAt.comp (Real.continuousAt_log hx.ne'))
  refine ⟨A,ha,?_⟩
  filter_upwards [ht.tendsto.eventually hl,lt_mem_nhds hx] with y hy hy'
  rwa [(ray_eq hb hy').2.2] at hy

lemma whole_interval {Q : ℝ → Prop} (h : ∀ᶠ L : ℝ in atTop, Q (opening L)) :
    ∀ᶠ b : ℝ in 𝓝[>] 3, Q b := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop (0:ℝ)))
  have ha := (hA _ le_rfl).2
  have h₁ : 3 < opening A := by
    unfold opening
    linarith only [div_pos (Real.exp_pos (-A)) ha]
  have he : Tendsto (fun L : ℝ => Real.exp (-L)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot)
  have ht : Tendsto opening atTop (𝓝 3) := by
    simpa [opening] using! ((he.div_atTop tendsto_id).const_add 1).const_mul 3
  filter_upwards [Ioo_mem_nhdsGT h₁] with b hb
  obtain ⟨B,hB,hb'⟩ := ((eventually_ge_atTop A).and (ht.eventually (gt_mem_nhds hb.1))).exists
  have hc : ContinuousOn opening (Set.Icc A B) := by
    refine continuousOn_const.mul (continuousOn_const.add
      (continuous_id.neg.rexp.continuousOn.div continuousOn_id ?_))
    exact fun _ hL => (ha.trans_le hL.1).ne'
  obtain ⟨L,hL,rfl⟩ := intermediate_value_Icc' hB hc
    (show b ∈ Set.Icc (opening B) (opening A) from ⟨le_of_lt hb',hb.2.le⟩)
  exact (hA _ hL.1).1

end
end MayerRatios.Slit
