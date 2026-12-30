module

public import MayerRatios.BarrierTies

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Set Metric

variable {κ : Fluid} {a r : ℝ} {z s : ℂ} {P : ℂ → ℂ}

lemma compact_roots (κ : Fluid) (z : ℂ) (d : ℝ) :
    IsCompact {s : ℂ | κ.H z s = 0 ∧ d ≤ s.re} := by
  apply (isCompact_closedBall (0:ℂ) (‖z‖ * κ.major d)).of_isClosed_subset
  · exact (isClosed_eq (show Continuous (κ.H z) from
    continuous_id.sub (continuous_const.mul
      (continuous_iff_continuousAt.mpr fun w => (κ.analytic w).continuousAt))) continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  rintro s ⟨hs,hs'⟩
  rw [mem_closedBall_zero_iff]
  calc ‖s‖ = ‖z‖ * ‖κ.β s‖ := (congrArg norm (sub_eq_zero.mp hs)).trans (norm_mul _ _)
       _ ≤ _ := mul_le_mul_of_nonneg_left
         ((κ.norm s).trans (κ.major_anti hs')) (norm_nonneg _)

def exceptional (κ : Fluid) := activity κ '' {s | critical κ s = 0} ∪
  (fun q : ℂ × ℂ => activity κ q.1) '' ties κ

lemma typical (κ : Fluid) : Dense (exceptional κ)ᶜ :=
  dense_of_mem_residual ((critical_meagre κ).union (ties_meagre κ))

lemma regular_at (hz : z ∉ exceptional κ) (hs : κ.H z s = 0) :
    critical κ s ≠ 0 :=
  fun he => hz (Or.inl ⟨s,he,activity_eq hs⟩)

lemma find_leader
    (hz : z ∉ exceptional κ) (hs : κ.H z s = 0) :
    ∃ u : ℂ, κ.Leads z u ∧ s.re ≤ u.re := by
  obtain ⟨u,⟨hu,hle⟩,hmax⟩ :=
    (compact_roots κ z s.re).exists_isMaxOn ⟨s,hs,le_rfl⟩ Complex.continuous_re.continuousOn
  refine ⟨u,⟨hu,?_,?_⟩,hle⟩
  · rw [derivH hu]
    exact div_ne_zero (regular_at hz hu) (H_ne hu)
  intro t ht hne
  by_contra! he
  have hu' : t.re ≤ u.re := hmax (show t ∈ {w | κ.H z w = 0 ∧ s.re ≤ w.re} from
    ⟨ht,hle.trans he⟩)
  exact hz (Or.inr ⟨(t,u),⟨H_ne ht,H_ne hu,regular_at hz ht,regular_at hz hu,
    (activity_eq ht).trans (activity_eq hu).symm,hne,hu'.antisymm he⟩,activity_eq ht⟩)

lemma open_activity (hb : κ.β s ≠ 0) :
    𝓝 (activity κ s) ≤ map (activity κ) (𝓝 s) := by
  refine (analyticActivity hb).eventually_constant_or_nhds_le_map_nhds.resolve_left fun he => ?_
  have ha : AnalyticOnNhd ℂ (κ.H (activity κ s)) univ :=
    fun w _ => analyticAt_id.sub (analyticAt_const.mul (κ.analytic w))
  have hz : κ.H (activity κ s) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [he,(κ.analytic s).continuousAt.eventually_ne hb] with w hw he'
    simpa only [hw] using H_activity he'
  have ht := ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    isPreconnected_univ (mem_univ _) hz
  have h0 : activity κ s = 0 := by simpa [Fluid.H] using ht (mem_univ 0)
  simpa [Fluid.H,h0] using ht (mem_univ 1)

lemma persists {D : Set ℂ} (ho : IsOpen D) (ha : AnalyticOnNhd ℂ P D) (hz : z ∈ D)
    (hs : κ.H z s = 0) (hb : (P z).re < s.re) :
    ∀ᶠ w in 𝓝 z, w ∈ D ∧ ∃ t : ℂ, κ.H w t = 0 ∧ (P w).re < t.re := by
  have he := activity_eq hs
  have ht : Tendsto (activity κ) (𝓝 s) (𝓝 z) := he ▸ (analyticActivity (H_ne hs)).continuousAt
  apply (show 𝓝 z ≤ map (activity κ) (𝓝 s) by rw [← he]; exact open_activity (H_ne hs))
  rw [Filter.mem_map]
  have hq := Complex.continuous_re.continuousAt.tendsto.comp ((ha z hz).continuousAt.tendsto.comp ht)
  filter_upwards [ht.eventually (ho.eventually_mem hz),
    (κ.analytic s).continuousAt.eventually_ne (H_ne hs),
    hq.eventually_lt Complex.continuous_re.continuousAt.tendsto hb]
    with t hD ht hlt
  exact ⟨hD,t,H_activity ht,hlt⟩

lemma choose_leader
    {D : Set ℂ} (ho : IsOpen D) (hP : AnalyticOnNhd ℂ P D) (hz : z ∈ D)
    (hs : κ.H z s = 0) (hb : (P z).re < s.re) :
    ∃ w ∈ D, ∃ u, κ.Leads w u ∧ (P w).re < u.re := by
  let U := {w : ℂ | w ∈ D ∧ ∃ t : ℂ, κ.H w t = 0 ∧ (P w).re < t.re}
  have hu : U ∈ 𝓝 z := persists ho hP hz hs hb
  obtain ⟨w,hw,hwD,t,ht,hgt⟩ := (typical κ).inter_nhds_nonempty hu
  obtain ⟨u,hl,hlt⟩ := find_leader hw ht
  exact ⟨w,hwD,u,hl,hgt.trans_le hlt⟩

end
end MayerRatios.Barrier
