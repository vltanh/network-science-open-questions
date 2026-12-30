module

public import MayerRatios.DualPressure

@[expose] public section

namespace MayerRatios

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Packing

namespace Canonical

lemma approach_close : Tendsto density (𝓝[>] 0) (𝓝 closeDensity) := by
  have h : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  change Tendsto (fun δ => closeDensity / (1+δ)) _ _
  simpa [Pi.div_def] using (tendsto_const_nhds (x := closeDensity)).div
    (h.const_add 1) (by norm_num)

lemma receding {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ)) :
    Tendsto (fun δ => optimizer (density δ)) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro A
  obtain ⟨B,hB,h₁,h₂⟩ := ((eventually_gt_atTop A).and
    ((hp.eventually (gt_mem_nhds (show γ < γ+1 by linarith))).and
      (Real.tendsto_log_atTop.eventually (eventually_gt_atTop (|γ|+|A|+1))))).exists
  have he : p B < (B - A)*closeDensity := by
    rw [← div_lt_iff₀ close_pos]
    unfold excess at h₁
    unfold p
    linarith [le_abs_self γ,le_abs_self A,abs_nonneg γ,abs_nonneg A]
  filter_upwards [self_mem_nhdsWithin,(approach_close.const_mul (B-A)).eventually
    (lt_mem_nhds he)] with δ hδ hlt
  by_contra! ht
  have hr := interior (show 0 < δ from hδ)
  have hu := optimal hp hr B
  linarith only [hu,nonneg (optimizer (density δ)),hlt,mul_lt_mul_of_pos_right ht hr.1]

lemma free_volume {γ : ℝ} (hp : Tendsto excess atTop (𝓝 γ)) :
    Tendsto (fun δ => δ / closeDensity * p (optimizer (density δ))) (𝓝[>] 0) (𝓝 3) := by
  let T := fun δ => optimizer (density δ)
  have hT : Tendsto T (𝓝[>] 0) atTop := receding hp
  have hδ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun δ => T δ * (1 - density δ / closeDensity)) (𝓝[>] 0) (𝓝 3) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [self_mem_nhdsWithin,hT.eventually (supportingLimit hp ε hε)] with δ hd hh
    rw [Real.dist_eq]
    exact hh _ (optimal hp (interior hd))
  have hc := close_pos
  have h' : Tendsto (fun δ => (T δ * (1 - density δ / closeDensity)) * (1 + δ) *
      (p (T δ) / T δ) / closeDensity) (𝓝[>] 0) (𝓝 3) := by
    simpa [hc.ne'] using (((h.mul (hδ.const_add 1)).mul ((leading hp).comp hT)).div_const closeDensity)
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin,hT.eventually (eventually_gt_atTop 0)] with δ hd ht
  change 0 < δ at hd
  change _ = δ / closeDensity * p (T δ)
  unfold density
  field_simp
  ring

end Canonical

end
end MayerRatios
