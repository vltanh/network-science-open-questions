module

public import MayerRatios.BarrierChoose
public import MayerRatios.BarrierDomRoot

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {κ : Fluid} {x y : ℝ} {s : ℂ}

lemma lead_real
    (hx : 0 < x) (hs : s.im = 0) (hr : κ.H x s = 0) : κ.Leads x s := by
  have he : s = (s.re:ℂ) := (Complex.ext rfl hs)
  have hq : s.re = x * κ.major s.re := by
    have hst := sub_eq_zero.mp hr
    rw [he,κ.real_value] at hst
    exact_mod_cast hst
  refine ⟨hr,?_,?_⟩
  · have h₁ := κ.derivative_negative s.re
    have h₂ : 0 < (deriv (κ.H x) s).re := by
      rw [he,Dominance.deriv_H,Complex.sub_re,Complex.one_re,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      linarith only [mul_neg_of_pos_of_neg hx h₁]
    exact fun he => by simp [he] at h₂
  intro t ht hne
  by_contra! hle
  have hg : ‖t‖ ≤ s.re := calc
    ‖t‖ = ‖(x:ℂ)‖ * ‖κ.β t‖ := (congrArg norm (sub_eq_zero.mp ht)).trans (norm_mul _ _)
    _ = x * ‖κ.β t‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
    _ ≤ x * κ.major s.re :=
      mul_le_mul_of_nonneg_left ((κ.norm t).trans (κ.major_anti hle)) hx.le
    _ = _ := hq.symm
  have hle' : t.re ≤ ‖t‖ := (le_abs_self _).trans t.abs_re_le_norm
  have hre := (hle'.trans hg).antisymm hle
  have heq := hle'.antisymm (hg.trans hle)
  apply hne
  apply Complex.ext hre
  rw [hs]
  have hs' := Complex.sq_norm t
  rw [Complex.normSq_apply,← heq] at hs'
  nlinarith

end
end MayerRatios.Barrier
