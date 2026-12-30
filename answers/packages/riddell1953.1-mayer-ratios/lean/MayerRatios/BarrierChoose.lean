module

public import MayerRatios.BarrierTies

@[expose] public section

namespace MayerRatios.Barrier

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open Set Metric

variable {h p a r : ℝ} {z s : ℂ} {P : ℂ → ℂ}

def major (h p u : ℝ) :=
  p * Real.exp (-u) + (1-p) * Real.exp (-(1+h)*u)

lemma major_mono (hh : 0 < h) (hp : 0 < p) (hp' : p ≤ 1) : Antitone (major h p) := by
  intro u v huv
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg huv)) hp.le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left huv (by linarith))) (by linarith))

lemma normB (h : ℝ) (hp : 0 < p) (hp' : p ≤ 1) (s : ℂ) :
    ‖B h p s‖ ≤ major h p s.re := by
  refine (norm_add_le _ _).trans_eq ?_
  have hu : (1:ℂ) - p = ((1-p:ℝ):ℂ) := by push_cast; rfl
  rw [norm_mul,norm_mul,hu,Complex.norm_exp,Complex.norm_exp,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_nonneg (sub_nonneg.mpr hp')]
  simp [major,Complex.mul_re]

lemma H_cont (h p : ℝ) : Continuous (fun w : ℂ × ℂ => H h p w.1 w.2) := by
  unfold H B
  fun_prop

lemma compact_roots (hh : 0 < h) (hp : 0 < p) (hp' : p ≤ 1) (z : ℂ) (d : ℝ) :
    IsCompact {s : ℂ | H h p z s = 0 ∧ d ≤ s.re} := by
  apply (isCompact_closedBall (0:ℂ) (‖z‖ * major h p d)).of_isClosed_subset
  · exact (isClosed_eq (show Continuous (H h p z) by unfold H B; fun_prop) continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  rintro s ⟨hs,hs'⟩
  rw [mem_closedBall_zero_iff]
  calc ‖s‖ = ‖z‖ * ‖B h p s‖ := (congrArg norm (sub_eq_zero.mp hs)).trans (norm_mul _ _)
       _ ≤ _ := mul_le_mul_of_nonneg_left
         ((normB h hp hp' s).trans (major_mono hh hp hp' hs')) (norm_nonneg _)

def exceptional (h p : ℝ) := activity h p '' {s | critical h p s = 0} ∪
  (fun q : ℂ × ℂ => activity h p q.1) '' ties h p

lemma typical (h p : ℝ) : Dense (exceptional h p)ᶜ :=
  dense_of_mem_residual ((critical_meagre h p).union (ties_meagre h p))

lemma regular_at (hz : z ∉ exceptional h p) (hs : H h p z s = 0) :
    critical h p s ≠ 0 :=
  fun he => hz (Or.inl ⟨s,he,activity_eq hs⟩)

lemma find_leader (hh : 0 < h) (hp : 0 < p) (hp' : p ≤ 1)
    (hz : z ∉ exceptional h p) (hs : H h p z s = 0) :
    ∃ u : ℂ, Leads h p z u ∧ s.re ≤ u.re := by
  obtain ⟨u,⟨hu,hle⟩,hmax⟩ :=
    (compact_roots hh hp hp' z s.re).exists_isMaxOn ⟨s,hs,le_rfl⟩ Complex.continuous_re.continuousOn
  refine ⟨u,⟨hu,?_,?_⟩,hle⟩
  · rw [derivH hu]
    exact div_ne_zero (regular_at hz hu) (H_ne hu)
  intro t ht hne
  by_contra! he
  have hu' : t.re ≤ u.re := hmax (show t ∈ {w | H h p z w = 0 ∧ s.re ≤ w.re} from
    ⟨ht,hle.trans he⟩)
  exact hz (Or.inr ⟨(t,u),⟨H_ne ht,H_ne hu,regular_at hz ht,regular_at hz hu,
    (activity_eq ht).trans (activity_eq hu).symm,hne,hu'.antisymm he⟩,activity_eq ht⟩)

lemma open_activity (hb : B h p s ≠ 0) :
    𝓝 (activity h p s) ≤ map (activity h p) (𝓝 s) := by
  refine (analyticActivity hb).eventually_constant_or_nhds_le_map_nhds.resolve_left fun he => ?_
  have ha : AnalyticOnNhd ℂ (H h p (activity h p s)) univ :=
    fun w _ => analyticAt_id.sub (analyticAt_const.mul (analyticB h p w))
  have hz : H h p (activity h p s) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [he,(analyticB h p s).continuousAt.eventually_ne hb] with w hw he'
    simpa only [hw] using H_activity he'
  have ht := ha.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    isPreconnected_univ (mem_univ _) hz
  have h0 : activity h p s = 0 := by simpa [H] using ht (mem_univ 0)
  simpa [H,h0] using ht (mem_univ 1)

lemma persists {D : Set ℂ} (ho : IsOpen D) (ha : AnalyticOnNhd ℂ P D) (hz : z ∈ D)
    (hs : H h p z s = 0) (hb : (P z).re < s.re) :
    ∀ᶠ w in 𝓝 z, w ∈ D ∧ ∃ t : ℂ, H h p w t = 0 ∧ (P w).re < t.re := by
  have he := activity_eq hs
  have ht : Tendsto (activity h p) (𝓝 s) (𝓝 z) := he ▸ (analyticActivity (H_ne hs)).continuousAt
  apply (show 𝓝 z ≤ map (activity h p) (𝓝 s) by rw [← he]; exact open_activity (H_ne hs))
  rw [Filter.mem_map]
  have hq := Complex.continuous_re.continuousAt.tendsto.comp ((ha z hz).continuousAt.tendsto.comp ht)
  filter_upwards [ht.eventually (ho.eventually_mem hz),
    (analyticB h p s).continuousAt.eventually_ne (H_ne hs),
    hq.eventually_lt Complex.continuous_re.continuousAt.tendsto hb]
    with t hD ht hlt
  exact ⟨hD,t,H_activity ht,hlt⟩

lemma choose_leader (hh : 0 < h) (hp : 0 < p) (hp' : p ≤ 1)
    {D : Set ℂ} (ho : IsOpen D) (hP : AnalyticOnNhd ℂ P D) (hz : z ∈ D)
    (hs : H h p z s = 0) (hb : (P z).re < s.re) :
    ∃ w ∈ D, ∃ u, Leads h p w u ∧ (P w).re < u.re := by
  let U := {w : ℂ | w ∈ D ∧ ∃ t : ℂ, H h p w t = 0 ∧ (P w).re < t.re}
  have hu : U ∈ 𝓝 z := persists ho hP hz hs hb
  obtain ⟨w,hw,hwD,t,ht,hgt⟩ := (typical h p).inter_nhds_nonempty hu
  obtain ⟨u,hl,hlt⟩ := find_leader hh hp hp' hw ht
  exact ⟨w,hwD,u,hl,hgt.trans_le hlt⟩

end
end MayerRatios.Barrier
