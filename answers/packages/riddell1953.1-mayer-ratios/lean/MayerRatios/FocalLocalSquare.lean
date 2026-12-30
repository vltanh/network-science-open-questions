module

public import MayerRatios.FocalDefs

@[expose] public section

namespace MayerRatios.Focal.Square

open Filter Topology
open scoped Classical
noncomputable section

variable {A H : ℂ → ℂ} {c : ℂ}

/-- The first coefficient left by two divided differences is half the second derivative. -/
lemma value (ha : AnalyticAt ℂ A c) :
    deriv (deriv A) c = 2 * dslope (dslope A c) c c := by
  let D := dslope A c
  have hD : AnalyticAt ℂ D c := ha.dslope c
  have h₀ (z : ℂ) : A z = A c + (z-c) * D z := by
    have h := sub_smul_dslope A c z
    rw [smul_eq_mul] at h
    rw [show (z-c) * D z = _ from h,add_sub_cancel]
  have he : deriv A =ᶠ[𝓝 c] fun z => D z + (z-c) * deriv D z := by
    filter_upwards [hD.eventually_analyticAt] with z hz
    have hl := (((hasDerivAt_id' z).sub_const c).mul
      hz.differentiableAt.hasDerivAt).const_add (A c)
    have hv := hl.congr_of_eventuallyEq (show A =ᶠ[𝓝 z] fun y => A c + (y-c) * D y
      from Eventually.of_forall h₀)
    simpa only [one_mul] using hv.deriv
  have ht := hD.differentiableAt.hasDerivAt.add (((hasDerivAt_id' c).sub_const c).mul
    hD.deriv.differentiableAt.hasDerivAt)
  rw [dslope_same]
  change deriv (deriv A) c = 2 * deriv D c
  simpa only [one_mul,sub_self,zero_mul,add_zero,two_mul] using
    (ht.congr_of_eventuallyEq he).deriv

lemma factor (hd : deriv A c = 0) (z : ℂ) :
    A z = A c + (z-c)^2 * dslope (dslope A c) c z := by
  have h₀ := sub_smul_dslope A c z
  have h₁ := sub_smul_dslope (dslope A c) c z
  rw [smul_eq_mul,dslope_same,hd,sub_zero] at h₁
  rw [smul_eq_mul] at h₀
  rw [sq,mul_assoc,h₁,h₀,add_sub_cancel]

/-- Invert squaring at a nonzero square root of the central value. -/
lemma local_root (ha : AnalyticAt ℂ H c) (hn : H c ≠ 0) :
    ∃ B : ℂ → ℂ, AnalyticAt ℂ B c ∧ B c ≠ 0 ∧ ∀ᶠ z in 𝓝 c, B z ^ 2 = H z := by
  let a := Complex.exp (Complex.log (H c)/2)
  let f : ℂ → ℂ := fun z => z^2
  have he : f a = H c := by
    change Complex.exp _ ^ 2 = H c
    rw [sq,← Complex.exp_add,add_halves,Complex.exp_log hn]
  have hf : AnalyticAt ℂ f a := analyticAt_id.pow 2
  have hd : deriv f a ≠ 0 := by
    have h : deriv f a = 2 * a := by
      rw [show f = (fun z : ℂ => z)^2 by ext z; simp [f]]
      simp
    rw [h]
    exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  let S := hf.hasStrictDerivAt.localInverse f (deriv f a) a hd
  have hs : AnalyticAt ℂ S (H c) := by
    rw [← he]
    exact hf.analyticAt_localInverse hd
  have hi : ∀ᶠ y in 𝓝 (H c), f (S y) = y := by
    rw [← he]
    exact hf.hasStrictDerivAt.eventually_right_inverse hd
  have hq : ∀ᶠ z in 𝓝 c, (S (H z))^2 = H z := ha.continuousAt.tendsto.eventually hi
  refine ⟨S ∘ H,hs.comp ha,?_,hq⟩
  intro hz
  change S (H c) = 0 at hz
  exact hn (by rw [← hq.self_of_nhds,hz]; norm_num)

end
end MayerRatios.Focal.Square
