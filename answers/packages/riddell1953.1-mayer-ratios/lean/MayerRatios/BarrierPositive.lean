module

public import MayerRatios.BarrierChoose

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {h p x y : ℝ} {s : ℂ}

lemma B_real (h p y : ℝ) : B h p y = (major h p y : ℂ) := by
  unfold major B
  push_cast
  rfl

lemma derivative_real (h p y : ℝ) :
    deriv (B h p) (y:ℂ) =
      ((-(p * Real.exp (-y)) - (1-p)*(1+h)*Real.exp (-(1+h)*y) : ℝ) : ℂ) := by
  have hc := (((hasDerivAt_id' (y:ℂ)).neg.cexp.const_mul (p:ℂ)).add
    ((((hasDerivAt_id' (y:ℂ)).const_mul (-(1+(h:ℂ)))).cexp).const_mul (1-(p:ℂ))))
  unfold B
  refine hc.deriv.trans ?_
  simp only [Pi.neg_apply]
  push_cast
  ring

lemma major_pos (h : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (y : ℝ) : 0 < major h p y :=
  add_pos_of_pos_of_nonneg (mul_pos hp (Real.exp_pos _))
    (mul_nonneg (sub_nonneg.mpr hp') (Real.exp_pos _).le)

lemma lead_real (hh : 0 < h) (hp : 0 < p) (hp' : p ≤ 1)
    (hx : 0 < x) (hs : s.im = 0) (hr : H h p x s = 0) : Leads h p x s := by
  have he : s = (s.re:ℂ) := (Complex.ext rfl hs)
  have hq : s.re = x * major h p s.re := by
    have hst := sub_eq_zero.mp hr
    rw [he,B_real] at hst
    exact_mod_cast hst
  refine ⟨hr,?_,?_⟩
  · rw [he,derivH (he ▸ hr),critical,B_real,derivative_real]
    refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr (major_pos h hp hp' _).ne')
    norm_cast
    have hb : 0 < s.re := hq.symm ▸ mul_pos hx (major_pos h hp hp' _)
    have hg : 0 ≤ (1-p)*(1+h)*Real.exp (-(1+h)*s.re) := by
      have h0 : 0 ≤ 1-p := sub_nonneg.mpr hp'
      positivity
    have hn := mul_neg_of_pos_of_neg hb
      (show -(p*Real.exp (-s.re)) - (1-p)*(1+h)*Real.exp (-(1+h)*s.re) < 0 from
        sub_neg_of_lt (lt_of_lt_of_le (neg_neg_of_pos (by positivity)) hg))
    linarith [major_pos h hp hp' s.re]
  intro t ht hne
  by_contra! hle
  have hg : ‖t‖ ≤ s.re := calc
    ‖t‖ = ‖(x:ℂ)‖ * ‖B h p t‖ := (congrArg norm (sub_eq_zero.mp ht)).trans (norm_mul _ _)
    _ = x * ‖B h p t‖ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
    _ ≤ x * major h p s.re :=
      mul_le_mul_of_nonneg_left ((normB h hp hp' t).trans (major_mono hh hp hp' hle)) hx.le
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
