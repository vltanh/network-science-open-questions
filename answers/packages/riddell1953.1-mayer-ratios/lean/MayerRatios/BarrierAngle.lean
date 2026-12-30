module

public import MayerRatios.BarrierThreshold
public import MayerRatios.BarrierWeak
public import MayerRatios.BarrierChoose
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Threshold
open scoped ComplexConjugate
variable {h p r : ℝ} {z s t : ℂ} {P : ℂ → ℂ}

lemma angle_ne (hh : 0 < h) (hw : h ≤ 1) (hp' : p ≤ 1)
    (hz : 0 < z.im) (hs : H h p z s = 0)
    (hy : 0 < s.im) (hπ : s.im < Real.pi) : (s * Complex.exp s).im ≠ 0 := by
  let v := s * Complex.exp s
  let g := (p:ℂ) + ((1-p:ℝ):ℂ)*Complex.exp (-(h:ℂ)*s)
  have he : v = z*g := by
    have hf : B h p s = Complex.exp (-s)*g := by
      rw [B,show -(1+(h:ℂ))*s = -s + -(h:ℂ)*s by ring,Complex.exp_add]
      unfold g
      push_cast
      ring
    have ha := sub_eq_zero.mp hs
    rw [hf] at ha
    calc v = z * (Complex.exp (-s)*g) * Complex.exp s := congrArg (· * Complex.exp s) ha
         _ = z*g*(Complex.exp (-s) * Complex.exp s) := by ring
         _ = z*g := by rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]
  have hg : g.im ≤ 0 := by
    have hu := Real.sin_pos_of_pos_of_lt_pi (mul_pos hh hy)
      ((mul_le_of_le_one_left hy.le hw).trans_lt hπ)
    simp only [g,Complex.add_im,Complex.ofReal_im,zero_add,Complex.mul_im,
      Complex.ofReal_re,zero_mul,add_zero,Complex.exp_im,Complex.neg_im,Complex.neg_re,
      neg_mul,Real.sin_neg]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp')
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr hu.le))
  intro hv
  have hneg : v.re < 0 := by
    have hu : v * Complex.exp (-s) = s := by
      rw [show v = _ from rfl,mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
    have hv' : v.im = 0 := hv
    have hi := congrArg Complex.im hu
    simp only [Complex.mul_im,Complex.exp_im,Complex.neg_im,Real.sin_neg,hv',zero_mul,
      add_zero] at hi
    by_contra! hn
    exact hy.not_ge (hi ▸ mul_nonpos_of_nonneg_of_nonpos hn (mul_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos _).le (neg_nonpos.mpr (Real.sin_pos_of_pos_of_lt_pi hy hπ).le)))
  have hge : 0 < Complex.normSq g := by
    apply Complex.normSq_pos.mpr
    intro hn
    simp [he,hn] at hneg
  have hu : v * conj g = z * Complex.normSq g := by rw [he,mul_assoc,Complex.mul_conj]
  have hi := congrArg Complex.im hu
  have hv' : v.im = 0 := hv
  simp only [Complex.mul_im,hv',Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,zero_mul,zero_add,add_zero] at hi
  exact (mul_pos hz hge).not_ge (hi ▸ mul_nonpos_of_nonpos_of_nonneg hneg.le (neg_nonneg.mpr hg))

lemma angle_pos (hh : 0 < h) (hw : h ≤ 1) (hp' : p ≤ 1) (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ P (cut r))
    (he : ∀ z ∈ cut r, H h p z (P z) = 0)
    (hi : ∀ z : ℂ, 0 < z.im → 0 < (P z).im ∧ (P z).im < Real.pi)
    (hx : (P 1).im = 0 ∧ 0 < (P 1).re) (hz : 0 < z.im) :
    0 < (P z * Complex.exp (P z)).im := by
  let S := {z : ℂ | 0 < z.im}
  let f := fun w => (P w * Complex.exp (P w)).im
  have hc : ContinuousOn f S := by
    intro w hw
    have hu := (ha w (Or.inl (ne_of_gt hw))).continuousAt
    exact (Complex.continuous_im.continuousAt.comp (hu.mul hu.cexp)).continuousWithinAt
  have hk : IsPreconnected S := (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected
  have hp : ContinuousAt P 1 := (ha 1 (Or.inr ((neg_lt_zero.mpr hr).trans zero_lt_one))).continuousAt
  have ht : Tendsto (fun t : ℝ => 1 + t*Complex.I) (𝓝[>] 0) (𝓝 1) := by
    simpa using! (show Continuous (fun t : ℝ => 1 + t*Complex.I) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0) |>.tendsto
  have hd := hp.tendsto.comp ht
  obtain ⟨t,ht',hu,hv⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (((Complex.continuous_re.continuousAt.tendsto.comp hd).eventually (lt_mem_nhds hx.2)).and
      ((Complex.continuous_im.continuousAt.tendsto.comp hd).eventually (gt_mem_nhds
      (show (P 1).im < Real.pi / 2 by rw [hx.1]; exact Real.pi_div_two_pos))))).exists
  let w := 1 + t*Complex.I
  have hwz : 0 < w.im := by simpa [w] using (show 0 < t from ht')
  have hs := (hi w hwz).1
  have hcos := Real.cos_pos_of_mem_Ioo
    (show (P w).im ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) from
      ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans hs,hv⟩)
  have hf : 0 < f w := by
    unfold f
    rw [Complex.mul_im,Complex.exp_re,Complex.exp_im]
    exact add_pos (mul_pos hu (mul_pos (Real.exp_pos _)
      (Real.sin_pos_of_pos_of_lt_pi hs (hi w hwz).2))) (mul_pos hs (mul_pos (Real.exp_pos _) hcos))
  by_contra! hn
  obtain ⟨u,hu,hu'⟩ := hk.intermediate_value (show z ∈ S from hz) (show w ∈ S from hwz) hc
    (show (0:ℝ) ∈ Set.Icc (f z) (f w) from ⟨hn,hf.le⟩)
  exact angle_ne hh hw hp' hu (he u (Or.inl (ne_of_gt hu))) (hi u hu).1 (hi u hu).2 hu'

end
end MayerRatios.Barrier
