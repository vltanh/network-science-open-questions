module

public import MayerRatios.BarrierTie
public import MayerRatios.BarrierDom

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Threshold Dominance
variable {h p r : ℝ} {z s t : ℂ} {P : ℂ → ℂ} {D : Set ℂ}

lemma leader_local (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (ho : IsOpen D) (ha : AnalyticOnNhd ℂ P D)
    (he : ∀ z ∈ D, H h p z (P z) = 0) (hz : z ∈ D) (hd : Leads h p z (P z)) :
    ∀ᶠ w in 𝓝 z, w ∈ D ∧ Leads h p w (P w) := by
  have hc := (ha z hz).continuousAt
  obtain ⟨Q,_,hq,_⟩ := activity_branch (H_ne hd.1) (regular_branch ho ha he hz)
  have hu : ∀ᶠ t in 𝓝 (P z), ∀ w, H h p w t = 0 → t = Q w := by
    filter_upwards [hq] with t ht
    intro w hw
    rw [← activity_eq hw,ht]
  let M := (‖z‖+1)*Real.exp (2*|(P z).re-1|)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hc.tendsto
  have hv := (hr.prodMk_nhds tendsto_id).eventually (exclusion hd hu M)
  filter_upwards [ho.eventually_mem hz,hv,hc.tendsto.eventually hq,
    hr.eventually (eventually_gt_nhds (sub_lt_self _ zero_lt_one)),
    (continuous_norm.tendsto z).eventually (eventually_lt_nhds (lt_add_one ‖z‖))]
    with w hwD hv' hq' hre hn
  have hs := he _ hwD
  rw [activity_eq hs] at hq'
  refine ⟨hwD,hs,?_,?_⟩
  · rw [derivH hs]
    exact div_ne_zero (regular_branch ho ha he hwD) (H_ne hs)
  intro t ht hn'
  by_contra! hle
  refine hn' ((hv' t ?_ hle ht).trans hq')
  rw [Metric.mem_closedBall,dist_zero_right,sub_eq_zero.mp ht,norm_mul]
  exact mul_le_mul hn.le (B_bound hh hw hp hp' (hre.le.trans hle))
    (norm_nonneg _) (by positivity)

lemma lead_cut (hh : 0 < h) (hw : h ≤ 1) (hp : 0 < p) (hp' : p ≤ 1)
    (hr : 0 < r) (ha : AnalyticOnNhd ℂ P (cut r))
    (he : ∀ z ∈ cut r, H h p z (P z) = 0)
    (hu : ∀ z ∈ cut r, ∀ t, H h p z t = 0 → t.re = (P z).re → t = P z) :
    ∀ z ∈ cut r, Leads h p z (P z) := by
  let A := {w | w ∈ cut r ∧ Leads h p w (P w)}
  let C := {w | w ∈ cut r ∧ ∃ t, H h p w t = 0 ∧ (P w).re < t.re}
  have ho := open_cut r
  have hA : IsOpen A := isOpen_iff_mem_nhds.mpr fun _ hz =>
    leader_local hh hw hp hp' ho ha he hz.1 hz.2
  have hC : IsOpen C := by
    apply isOpen_iff_mem_nhds.mpr
    rintro w ⟨hw,t,ht,hg⟩
    exact persists ho ha hw ht hg
  have hd : Disjoint A C := by
    rw [Set.disjoint_left]
    rintro w ⟨_,hw⟩ ⟨_,t,ht,hg⟩
    exact hg.not_ge (hw.2.2 t ht (fun he' => hg.ne (congrArg Complex.re he'.symm))).le
  have hall : cut r ⊆ A ∪ C := by
    intro w hw
    by_cases h : w ∈ C
    · exact Or.inr h
    refine Or.inl ⟨hw,he w hw,?_,?_⟩
    · rw [derivH (he w hw)]
      exact div_ne_zero (regular_branch ho ha he hw) (H_ne (he w hw))
    intro t ht hn
    apply lt_of_le_of_ne
    · exact le_of_not_gt fun hgt => h ⟨hw,t,ht,hgt⟩
    exact fun he' => hn (hu w hw t ht he')
  have hv : (cut r ∩ A).Nonempty := by
    have h₀ := cut_zero hr
    refine ⟨0,h₀,(hall h₀).resolve_right ?_⟩
    rintro ⟨_,t,ht,hg⟩
    have h := he 0 h₀
    simp [H] at ht h
    simp [ht,h] at hg
  exact fun _ hz => ((cut_preconnected hr).subset_left_of_subset_union hA hC hd hall hv hz).2

end
end MayerRatios.Barrier
