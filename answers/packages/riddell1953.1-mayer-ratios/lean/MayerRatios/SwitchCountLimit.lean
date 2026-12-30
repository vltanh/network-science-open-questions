module

public import MayerRatios.BarrierVitali

@[expose] public section

namespace MayerRatios.Switch

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Barrier

namespace Counting

open Metric
open scoped ComplexConjugate

variable {F : ℂ → ℂ} {C δ r L : ℝ} {w : ℂ}

lemma real_error (R : Removal F r C) (hw : conj w = w) (hn : F w ≠ 0) :
    Real.log ‖F w‖ / L - symmetricLog R.G L w = R.loss w / L := by
  rw [R.log_product hn,symmetricLog,hw]
  ring

lemma real_lower (R : Removal F r C) (hL : 0 < L) (hd : 0 < δ)
    (h0 : ∀ z, ‖z‖ < δ → F z ≠ 0) (hw : conj w = w) (hr : ‖w‖ < r) (hn : F w ≠ 0) :
    Real.log ‖F w‖ / L - (R.k/L) * Real.log (1+δ⁻¹*r) ≤ symmetricLog R.G L w := by
  rw [sub_le_comm,real_error R hw hn,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (R.loss_upper hd h0 hr hn) hL.le

lemma real_upper (R : Removal F r C) (hL : 0 < L) (hd : 0 < δ)
    (h0 : ∀ z, ‖z‖ < δ → F z ≠ 0) (hw : conj w = w) (hr : ‖w‖ < δ/2) :
    symmetricLog R.G L w ≤ Real.log ‖F w‖ / L - (R.k/L) * Real.log (1/2) := by
  rw [le_sub_comm,real_error R hw (h0 w (hr.trans (half_lt_self hd))),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (R.loss_lower hd h0 hr) hL.le

/-- Analytic symmetrization in the disk coordinate. On the real diameter
this records the real part of the continued pressure. -/
def mirror (Q : ℂ → ℂ) (z : ℂ) := (Q z + conj (Q (conj z))) / ((2:ℝ):ℂ)

lemma mirror_re (Q : ℂ → ℂ) (hw : conj w = w) : (mirror Q w).re = (Q w).re := by
  rw [mirror,hw,Complex.div_ofReal_re,Complex.add_re,Complex.conj_re]
  ring

lemma mirror_im (Q : ℂ → ℂ) (x : ℝ) : (mirror Q x).im = 0 := by
  rw [mirror,Complex.div_ofReal_im]
  simp

lemma mirror_analytic {Q : ℂ → ℂ} (hQ : AnalyticOnNhd ℂ Q (ball 0 r)) :
    AnalyticOnNhd ℂ (mirror Q) (ball 0 r) := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro z hz
  have hz' : conj z ∈ ball (0:ℂ) r := by simpa [mem_ball] using hz
  exact (((hQ z hz).differentiableAt.add
    (differentiableAt_conj_conj_iff.mpr (hQ _ hz').differentiableAt)).div_const _).differentiableWithinAt

/-- Sublinear zero counts force the continued pressure to bound the observed
rate at every real point inside the disk. -/
lemma sparse {F : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {b : ℝ} {L : ℕ → ℝ}
    (hd : 0 < δ) (hc : 0 < C) (hL : ∀ j, 0 < L j)
    (h₀ : ∀ j z, ‖z‖ < δ → F j z ≠ 0)
    (hQ : AnalyticOnNhd ℂ Q (ball 0 r))
    (hr : ∀ᶠ x : ℝ in 𝓝 0,
      Tendsto (fun j => Real.log ‖F j x‖ / L j) atTop (𝓝 (Q x).re))
    (hw : ‖w‖ < r) (hw₀ : conj w = w) (hb : (Q w).re < b)
    (hn : ∀ j, F j w ≠ 0)
    (ht : Tendsto (fun j => Real.log ‖F j w‖ / L j) atTop (𝓝 b))
    (R : ∀ j, Removal (F j) r (C * L j))
    (hk : Tendsto (fun j => ((R j).k:ℝ) / L j) atTop (𝓝 0)) : False := by
  obtain ⟨s,hw',hsr⟩ := exists_between hw
  obtain ⟨t,hst,htr⟩ := exists_between hsr
  have hs := (norm_nonneg w).trans_lt hw'
  choose A ha hA he hi using fun j => reflected (hL j) hc (hs.trans hst) htr
    (R j).regular (R j).value (R j).bound
  obtain ⟨B,hB,φ,hφ,hB'⟩ := extract_limit hs hst ha hA
  have heq : Set.EqOn B (mirror Q) (ball 0 s) := by
    apply real_identity hs hB ((mirror_analytic hQ).mono (ball_subset_ball hsr.le))
    filter_upwards [ball_mem_nhds (0:ℝ) hs,ball_mem_nhds (0:ℝ) (half_pos hd),hr]
      with x hx hx' htx
    have hxs : ‖(x:ℂ)‖ < s := by simpa only [mem_ball_zero_iff,Complex.norm_real] using hx
    have hxd : ‖(x:ℂ)‖ < δ/2 := by simpa only [mem_ball_zero_iff,Complex.norm_real] using hx'
    have hc' (u : ℝ) := htx.sub (hk.mul_const u)
    simp only [zero_mul,sub_zero] at hc'
    have hv : Tendsto (fun j => A j x) atTop (𝓝 (mirror Q x)) := by
      apply cast_limit (fun j => hi j x) (mirror_im Q x)
      rw [mirror_re Q (Complex.conj_ofReal x)]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (hc' (Real.log (1+δ⁻¹*r))) (hc' (Real.log (1/2))) ?_ ?_
      · intro j
        simp only [he _ _ (hxs.trans hst)]
        exact real_lower (R j) (hL j) hd (h₀ j) (Complex.conj_ofReal x) (hxs.trans hsr)
          (h₀ j _ (hxd.trans (half_lt_self hd)))
      · intro j
        simp only [he _ _ (hxs.trans hst)]
        exact real_upper (R j) (hL j) hd (h₀ j) (Complex.conj_ofReal x) hxd
    exact tendsto_nhds_unique (hB' x hxs) (hv.comp hφ.tendsto_atTop)
  have ht' := Complex.continuous_re.continuousAt.tendsto.comp (hB' w hw')
  rw [heq (mem_ball_zero_iff.mpr hw'),mirror_re Q hw₀] at ht'
  have hq := ht.sub (hk.mul_const (Real.log (1+δ⁻¹*r)))
  simp only [zero_mul,sub_zero] at hq
  refine hb.not_ge (le_of_tendsto_of_tendsto (hq.comp hφ.tendsto_atTop) ht' ?_)
  filter_upwards with j
  simp only [Function.comp_apply,he _ _ (hw'.trans hst)]
  exact real_lower (R (φ j)) (hL _) hd (h₀ _) hw₀ hw (hn _)

end Counting

end
end MayerRatios.Switch
