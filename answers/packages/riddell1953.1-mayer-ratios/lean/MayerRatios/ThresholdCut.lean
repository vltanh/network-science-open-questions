module

public import MayerRatios.MonotoneMoments
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

namespace MayerRatios.Threshold

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Metric
variable {r : ℝ} {a : ℝ} {τ : Measure ℝ} {D u : ℝ → ℝ} {P : ℂ → ℂ}

def cut (r : ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ -r < z.re}

lemma open_cut (r : ℝ) : IsOpen (cut r) :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_re)

lemma cut_zero (hr : 0 < r) : (0:ℂ) ∈ cut r := Or.inr (by simpa)

lemma cut_preconnected (hr : 0 < r) : IsPreconnected (cut r) := by
  have h : StarConvex ℝ (0:ℂ) (cut r) := by
    intro y hy t v ht hv htv
    simp only [smul_zero,zero_add,cut,Set.mem_ofPred_eq,Complex.real_smul,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.mul_re,sub_zero] at *
    rcases hv.eq_or_lt with he|hv
    · right
      simpa [← he]
    rcases hy with hi|hl
    · exact Or.inl (mul_ne_zero hv.ne' hi)
    right
    nlinarith only [mul_lt_mul_of_pos_left hl hv,mul_nonneg ht hr.le,
      congrArg (fun x => x*r) htv]
  exact (h.isPathConnected (cut_zero hr)).isConnected.isPreconnected

lemma cut_ball (r : ℝ) : ball (0:ℂ) r ⊆ cut r := by
  intro z hz
  exact Or.inr (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))).1

lemma agree {A P : ℂ → ℂ} {S : Set ℂ}
    (hs : IsPreconnected S) (h₀ : 0 ∈ S)
    (hA : AnalyticOnNhd ℂ A S) (hP : AnalyticOnNhd ℂ P S)
    (h : ∀ᶠ x : ℝ in 𝓝[>] 0, A x = P x) : Set.EqOn A P S := by
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (x := 0) (s := Set.Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  exact hA.eqOn_of_preconnected_of_frequently_eq hP hs h₀ (ht.frequently h.frequently)

lemma equation (ht : Thresholds a τ) (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ P (cut r))
    (hp : ∀ᶠ x : ℝ in 𝓝[>] 0, P x = (physicalPressure (thresholdGas τ) (Real.log x) : ℂ)) :
    ∀ z ∈ cut r, P z = z*F τ (-P z) := by
  change Set.EqOn P (fun z => z*F τ (-P z)) (cut r)
  refine agree (cut_preconnected hr) (cut_zero hr) ha ?_ ?_
  · intro z hz
    exact analyticAt_id.fun_mul (((analytic_threshold ht).entire.analyticAt _).comp
      (ha z hz).neg)
  filter_upwards [hp,self_mem_nhdsWithin] with x hx hx'
  rw [hx]
  simpa only [Real.exp_log (show 0 < x from hx')] using (threshold_pressure ht (Real.log x)).2

lemma unique_real (ht : Thresholds a τ) {x : ℝ} (hx : 0 < x) {p q : ℝ}
    (hp : (p:ℂ) = x*F τ (-p)) (hq : (q:ℂ) = x*F τ (-q)) : p = q := by
  let g := fun y : ℝ => (F τ (y:ℂ)).re
  have hg : StrictMono g := by
    apply strictMono_of_deriv_pos
    intro y
    rw [show deriv g y = _ from ((derivative_threshold ht y).real_of_complex).deriv]
    exact (positive_threshold ht y).2
  have h {u : ℝ} (he : (u:ℂ) = x*F τ (-u)) : u = x*g (-u) := by
    simpa [g,Complex.mul_re] using congrArg Complex.re he
  by_contra hn
  rcases lt_or_gt_of_ne hn with h'|h'
  · exact h'.not_ge ((h hq).le.trans ((mul_le_mul_of_nonneg_left (hg.monotone
      (neg_le_neg h'.le)) hx.le).trans (h hp).ge))
  exact h'.not_ge ((h hp).le.trans ((mul_le_mul_of_nonneg_left (hg.monotone
    (neg_le_neg h'.le)) hx.le).trans (h hq).ge))

lemma branch (ht : Thresholds a τ) :
    ∃ P : ℂ → ℂ, AnalyticOnNhd ℂ P (cut (radius (thresholdGas τ))) ∧
      (∀ z ∈ cut (radius (thresholdGas τ)), P z = z * F τ (-P z)) ∧
      (∀ z : ℂ, 0 < z.im → 0 < (P z).im ∧ (P z).im < Real.pi/a) ∧
      ∀ t : ℝ, P (Real.exp t) = (physicalPressure (thresholdGas τ) t : ℂ) := by
  obtain ⟨u,D,hc,hr,_,hb⟩ := curve ht
  obtain ⟨ha,hi,hp⟩ := integrated ht.pos hc
  rw [hb,inv_inv] at ha
  have hR := (activityLaw (by decide) (thresholdTransform ht).1).1
  have he := equation ht hR (P := pressureIntegral a D) ha (pressure_germ ht hc hr)
  refine ⟨_,ha,he,hi,?_⟩
  intro t
  have hx := Real.exp_pos t
  let p := pressureIntegral a D (Real.exp t)
  have hs : (p.re:ℂ) = p := Complex.ext rfl (hp _ hx.le).1.symm
  have hu : p.re = physicalPressure (thresholdGas τ) t := by
    refine unique_real ht hx ?_ (threshold_pressure ht t).2
    rw [hs]
    exact he _ (Or.inr ((neg_lt_zero.mpr hR).trans hx))
  exact hs.symm.trans (congrArg Complex.ofReal hu)

end
end MayerRatios.Threshold
