module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import MayerRatios.Canonical

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing

private lemma local_lip_bound {H : ℝ → ℝ} {L b x : ℝ} (hx : x ∈ Set.Ioo 0 b)
    (hd : DifferentiableAt ℝ H x)
    (hl : ∀ y ∈ Set.Ioo 0 b, |H y - H x| ≤ L * |y-x|) :
    |deriv H x| ≤ L := by
  apply le_of_tendsto hd.hasDerivAt.tendsto_slope_zero.abs
  have ha : Tendsto (fun t : ℝ => x + t) (𝓝[≠] (0:ℝ)) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add
      (show Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,ha.eventually (isOpen_Ioo.mem_nhds hx)] with t ht hy
  have h : t ≠ 0 := ht
  have := hl _ hy
  rw [smul_eq_mul,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr h)]
  simpa [mul_comm] using this

/-- A positive Lipschitz volume factor determines the finite-system coefficient. -/
theorem pinnedLimit {n : ℕ} (hn : 0 < n) {q : ℝ → ℝ} (hq : RadialVolume n q) :
    Tendsto (coefficient n q) (𝓝[>] 0) (𝓝 (3 * (1 - 1 / (n:ℝ)))) := by
  obtain ⟨H,b,c,L,hb,hc,hL,hH,hl⟩ := hq
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < closeDensity := by unfold closeDensity; positivity
  have hδ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hbound : Tendsto (fun x : ℝ => x / n * (L/c)) (𝓝[>] 0) (𝓝 0) := by
    simpa [id] using (hδ.div_const (n:ℝ)).mul_const (L/c)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Ioo_mem_nhdsGT hb,hbound.eventually (gt_mem_nhds hε)] with x hx he
  obtain ⟨hlow,hder,_⟩ := hH x hx
  have hp := hc.trans_le hlow
  have hx0 := hx.1
  have heq : HasDerivAt (Real.log ∘ q) (((3*(n-1):ℕ):ℝ) * x⁻¹ + deriv H x / H x) x := by
    refine (((Real.hasDerivAt_log hx0.ne').const_mul ((3*(n-1):ℕ):ℝ)).add
      (hder.hasDerivAt.log hp.ne')).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    change Real.log (q y) = _
    rw [(hH y hy).2.2,Real.log_mul (pow_ne_zero _ hy.1.ne') (hc.trans_le (hH y hy).1).ne',
      Real.log_pow]
    rfl
  rw [Real.dist_eq,coefficient,pressureAt,heq.deriv]
  have hid : x / closeDensity * (closeDensity / n *
      (((3*(n-1):ℕ):ℝ) * x⁻¹ + deriv H x / H x)) -
        3 * (1 - 1 / (n:ℝ)) = x / n * (deriv H x / H x) := by
    rw [Nat.cast_mul,Nat.cast_sub (show 1 ≤ n from hn)]
    push_cast
    field_simp
    ring
  rw [hid,abs_mul,abs_of_pos (div_pos hx0 hn'),abs_div,abs_of_pos hp]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (div_le_div₀ hL.le (local_lip_bound hx hder (fun y hy => hl y hy x hx)) hc hlow)
    (div_pos hx0 hn').le) he

end
end MayerRatios
