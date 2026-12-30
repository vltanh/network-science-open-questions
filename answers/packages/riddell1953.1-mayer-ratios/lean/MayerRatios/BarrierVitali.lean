module

public import MayerRatios.BarrierLoss
public import MayerRatios.BarrierNormal

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Metric
open scoped ComplexConjugate

lemma real_identity {A P : ℂ → ℂ} {s : ℝ} (hs : 0 < s)
    (hA : AnalyticOnNhd ℂ A (ball 0 s)) (hP : AnalyticOnNhd ℂ P (ball 0 s))
    (h : ∀ᶠ x : ℝ in 𝓝 0, A x = P x) : Set.EqOn A P (ball 0 s) := by
  have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.continuousWithinAt
        (x := 0) (s := Set.Ioi 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  exact hA.eqOn_of_preconnected_of_frequently_eq hP (convex_ball (0:ℂ) s).isPreconnected
    (mem_ball_self hs) (ht.frequently (h.filter_mono nhdsWithin_le_nhds).frequently)

lemma cast_limit {f : ℕ → ℂ} {z : ℂ} (hf : ∀ j, (f j).im = 0) (hz : z.im = 0)
    (h : Tendsto (fun j => (f j).re) atTop (𝓝 z.re)) : Tendsto f atTop (𝓝 z) := by
  have hu : (fun j => ((f j).re : ℂ)) = f := funext fun j => Complex.ext rfl (hf j).symm
  have hv : (z.re : ℂ) = z := Complex.ext rfl hz.symm
  simpa only [Function.comp_def,hu,hv] using Complex.continuous_ofReal.continuousAt.tendsto.comp h

lemma no_sparse {F : ℕ → ℂ → ℂ} {P : ℂ → ℂ} {w : ℂ} {δ r b C : ℝ} {L : ℕ → ℝ}
    (hd : 0 < δ) (hc : 0 < C) (hL : ∀ j, 0 < L j)
    (hF : ∀ j z, ‖F j (conj z)‖ = ‖F j z‖)
    (h₀ : ∀ j z, ‖z‖ < δ → F j z ≠ 0)
    (hP : AnalyticOnNhd ℂ P (ball 0 r))
    (hr : ∀ x : ℝ, |x| < r → (P x).im = 0 ∧
      Tendsto (fun j => Real.log ‖F j x‖ / L j) atTop (𝓝 (P x).re))
    (hw : ‖w‖ < r) (hb : (P w).re < b)
    (hn : ∀ j, F j w ≠ 0)
    (ht : Tendsto (fun j => Real.log ‖F j w‖ / L j) atTop (𝓝 b))
    (R : ∀ j, Removal (F j) r (C * L j))
    (hk : Tendsto (fun j => ((R j).k:ℝ) / L j) atTop (𝓝 0)) : False := by
  obtain ⟨s,hw',hsr⟩ := exists_between hw
  obtain ⟨t,hst,htr⟩ := exists_between hsr
  have hs := (norm_nonneg w).trans_lt hw'
  have ht₀ := hs.trans hst
  choose A ha hA he hi using fun j => reflected (hL j) hc ht₀ htr (R j).regular
    (R j).value (R j).bound
  obtain ⟨B,hB,φ,hφ,hB'⟩ := extract_limit hs hst ha hA
  have heq : Set.EqOn B P (ball 0 s) := by
    apply real_identity hs hB (hP.mono (ball_subset_ball hsr.le))
    filter_upwards [ball_mem_nhds (0:ℝ) hs,ball_mem_nhds (0:ℝ) (half_pos hd)] with x hx hx'
    have hxs : ‖(x:ℂ)‖ < s := by simpa only [mem_ball_zero_iff,Complex.norm_real] using hx
    have hxd : ‖(x:ℂ)‖ < δ/2 := by simpa only [mem_ball_zero_iff,Complex.norm_real] using hx'
    obtain ⟨hpx,htx⟩ := hr x ((mem_ball_zero_iff.mp hx).trans hsr)
    have hc' (u : ℝ) := htx.sub (hk.mul_const u)
    simp only [zero_mul,sub_zero] at hc'
    have hv : Tendsto (fun j => A j x) atTop (𝓝 (P x)) := by
      refine cast_limit (fun j => hi j x) hpx (tendsto_of_tendsto_of_tendsto_of_le_of_le
        (hc' (Real.log (1+δ⁻¹*r))) (hc' (Real.log (1/2))) ?_ ?_)
      · intro j
        simp only [he _ _ (hxs.trans hst)]
        exact (R j).lower_log (hL j) (hF j) hd (h₀ j) (hxs.trans hsr)
          (h₀ j _ (hxd.trans (half_lt_self hd)))
      · intro j
        simp only [he _ _ (hxs.trans hst)]
        exact (R j).upper_log (hL j) (hF j) hd (h₀ j) hxd
    exact tendsto_nhds_unique (hB' x hxs) (hv.comp hφ.tendsto_atTop)
  have he' := heq (mem_ball_zero_iff.mpr hw')
  have ht' := Complex.continuous_re.continuousAt.tendsto.comp (hB' w hw')
  rw [he'] at ht'
  have hq := ht.sub (hk.mul_const (Real.log (1+δ⁻¹*r)))
  simp only [zero_mul,sub_zero] at hq
  refine hb.not_ge (le_of_tendsto_of_tendsto (hq.comp hφ.tendsto_atTop) ht' ?_)
  filter_upwards with j
  simp only [Function.comp_apply,he _ _ (hw'.trans hst)]
  exact (R (φ j)).lower_log (hL _) (hF _) hd (h₀ _) hw (hn _)

end
end MayerRatios.Barrier
