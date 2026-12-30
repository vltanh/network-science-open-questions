module

public import MayerRatios.SwitchDefs
public import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

variable {y b : ℝ} {w : ℂ}

namespace Branch

/-- Extend the parameter holomorphically. -/
def equation (y : ℝ) (u : ℂ × ℂ) :=
  (Real.sinc y:ℂ)*u.2 + c y + u.1 + (1+2*u.1*(c y:ℂ))*Complex.exp (-u.2) +
    u.1*Complex.exp (-2*u.2)

lemma analytic (y : ℝ) (u : ℂ × ℂ) : AnalyticAt ℂ (equation y) u := by
  unfold equation
  have h₁ : AnalyticAt ℂ (fun v : ℂ × ℂ => v.1) u := analyticAt_fst
  have h₂ : AnalyticAt ℂ (fun v : ℂ × ℂ => v.2) u := analyticAt_snd
  fun_prop

lemma left (y b : ℝ) (w : ℂ) :
    (fderiv ℂ (equation y) ((b:ℂ),w) ∘L ContinuousLinearMap.inl ℂ ℂ ℂ) 1 = tangent y w := by
  have h := ((analytic y ((b:ℂ),w)).hasStrictFDerivAt.hasFDerivAt.comp (b:ℂ)
    (hasFDerivAt_prodMk_left (b:ℂ) w)).hasDerivAt
  have hd : HasDerivAt (fun t : ℂ => equation y (t,w)) (tangent y w) b := by
    have he : (fun t : ℂ => equation y (t,w)) =
        (fun t : ℂ => W y 0 w + t * tangent y w) := by
      funext t
      simp only [equation,W,tangent,Complex.ofReal_zero]
      ring
    rw [he]
    simpa only [one_mul] using (((hasDerivAt_id' (b:ℂ)).mul_const
      (tangent y w)).const_add (W y 0 w))
  exact h.unique hd

lemma right (y b : ℝ) (w : ℂ) :
    (fderiv ℂ (equation y) ((b:ℂ),w) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) 1 = deriv (W y b) w := by
  exact ((analytic y ((b:ℂ),w)).hasStrictFDerivAt.hasFDerivAt.comp w
    (hasFDerivAt_prodMk_right (b:ℂ) w)).hasDerivAt.deriv.symm

lemma apply_scalar (L : ℂ →L[ℂ] ℂ) (t : ℂ) : L t = t * L 1 := by
  simpa only [smul_eq_mul,mul_one] using L.map_smul t 1

lemma invertible (L : ℂ →L[ℂ] ℂ) (h : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (.mk0 _ h),?_⟩
  apply ContinuousLinearMap.ext
  intro t
  exact (apply_scalar L t).symm

lemma inverse (L : ℂ →L[ℂ] ℂ) (h : L 1 ≠ 0) (t : ℂ) :
    L.inverse t = t / L 1 := by
  rw [eq_div_iff h,← apply_scalar]
  exact (invertible L h).self_apply_inverse t

end Branch

/-- A simple imaginary root extends to a differentiable branch, with the displayed
velocity and local uniqueness. -/
theorem localBranch (he : W y b w = 0) (hd : deriv (W y b) w ≠ 0) :
    ∃ f : ℝ → ℂ, f b = w ∧ HasDerivAt f (-tangent y w / deriv (W y b) w) b ∧
      (∀ᶠ r in 𝓝 b, W y r (f r) = 0) ∧
      (∀ᶠ u : ℝ × ℂ in 𝓝 (b,w), W y u.1 u.2 = 0 → f u.1 = u.2) := by
  let p : ℂ × ℂ := ((b:ℂ),w)
  let L := fderiv ℂ (Branch.equation y) p ∘L ContinuousLinearMap.inr ℂ ℂ ℂ
  let K := fderiv ℂ (Branch.equation y) p ∘L ContinuousLinearMap.inl ℂ ℂ ℂ
  have h₁ : K 1 = tangent y w := Branch.left y b w
  have h₂ : L 1 = deriv (W y b) w := Branch.right y b w
  have hn := h₂.trans_ne hd
  have ha := (Branch.analytic y p).hasStrictFDerivAt
  have hi := Branch.invertible L hn
  let F := ha.implicitFunctionOfProdDomain hi
  have hlocal : ∀ᶠ t : ℂ × ℂ in 𝓝 p, Branch.equation y t = 0 ↔ F t.1 = t.2 := by
    have h := ha.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
    rwa [show Branch.equation y p = 0 from he] at h
  refine ⟨fun r => F (r:ℂ),hlocal.self_of_nhds.mp he,?_,?_,?_⟩
  · have hf : HasDerivAt F (-L.inverse (K 1)) (b:ℂ) :=
      (ha.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).hasFDerivAt.hasDerivAt
    rw [Branch.inverse L hn,h₁,h₂,← neg_div] at hf
    exact hf.comp_ofReal
  · have h := ha.eventually_apply_implicitFunctionOfProdDomain hi
    rw [show Branch.equation y p = 0 from he] at h
    exact (Complex.continuous_ofReal.tendsto b).eventually h
  · have ht : Tendsto (fun t : ℝ × ℂ => ((t.1:ℂ),t.2)) (𝓝 (b,w)) (𝓝 p) :=
      (show Continuous (fun t : ℝ × ℂ => ((t.1:ℂ),t.2)) by fun_prop).tendsto _
    exact (ht.eventually hlocal).mono fun _ ht' => ht'.mp

end
end MayerRatios.Switch
