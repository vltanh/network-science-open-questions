module

public import Excess.Shape

@[expose] public section
open Finset Filter Set Topology
open scoped Classical
noncomputable section

namespace Excess



private theorem globalPeak (I : ℝ → ℝ) (hc : Continuous I)
    (hl : Tendsto I atBot (𝓝 0)) (hr : Tendsto I atTop (𝓝 1))
    (ho : ∃ x, 1 < I x) :
    ∃ b, 1 < I b ∧ ∀ x, I x ≤ I b := by
  obtain ⟨v,hv⟩ := ho
  obtain ⟨s,hs⟩ := eventually_atBot.mp (hl.eventually_lt_const (zero_lt_one.trans hv))
  obtain ⟨t,ht⟩ := eventually_atTop.mp (hr.eventually_lt_const hv)
  have hm : v ∈ Set.Icc (min s v) (max t v) := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨b,_,hb⟩ := isCompact_Icc.exists_isMaxOn ⟨v,hm⟩ hc.continuousOn
  have he : I v ≤ I b := hb hm
  refine ⟨b,hv.trans_le he,fun x => ?_⟩
  by_cases ha : min s v ≤ x
  · by_cases hd : x ≤ max t v
    · exact hb (show x ∈ Set.Icc _ _ from ⟨ha,hd⟩)
    · exact (ht x ((le_max_left _ _).trans (le_of_not_ge hd))).le.trans he
  · exact (hs x ((le_of_not_ge ha).trans (min_le_left _ _))).le.trans he

/-- The strict three-point condition and endpoint limits give a unique peak and crossing. See `thm:peak`. -/
theorem singlePeak (I : ℝ → ℝ) (hc : Continuous I)
    (hl : Tendsto I atBot (𝓝 0)) (hr : Tendsto I atTop (𝓝 1))
    (hs : StrictPeakCondition I) (ho : ∃ x, 1 < I x) : Shape I := by
  obtain ⟨b,hb,hmax⟩ := globalPeak I hc hl hr ho
  have rise : StrictMonoOn I (Set.Iic b) := by
    intro x hx y hy h
    rcases lt_or_eq_of_le (show y ≤ b from hy) with l|rfl
    · exact (hs x y b h l).resolve_right (hmax y).not_gt
    · obtain ⟨z,hz,hz'⟩ := exists_between h
      exact ((hs x z y hz hz').resolve_right (hmax z).not_gt).trans_le (hmax z)
  have fall : StrictAntiOn I (Set.Ici b) := by
    intro x hx y hy h
    rcases lt_or_eq_of_le (show b ≤ x from hx) with l|rfl
    · exact (hs b x y l h).resolve_left (hmax x).not_gt
    · obtain ⟨z,hz,hz'⟩ := exists_between h
      exact ((hs b z y hz hz').resolve_left (hmax z).not_gt).trans_le (hmax z)
  have above (x : ℝ) (h : b ≤ x) : 1 < I x := by
    obtain ⟨z,hz⟩ := exists_gt x
    have h₁ := fall (show x ∈ Set.Ici b from h) (h.trans hz.le) hz
    have h₂ : 1 ≤ I z := le_of_tendsto hr (by
      filter_upwards [eventually_gt_atTop z] with t ht
      exact (fall (h.trans hz.le) (h.trans (hz.trans ht).le) ht).le)
    exact h₂.trans_lt h₁
  obtain ⟨w,hw,hw'⟩ := ((hl.eventually_lt_const zero_lt_one).and
    (eventually_le_atBot b)).exists
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc hw' hc.continuousOn
    (show (1:ℝ) ∈ Set.Icc (I w) (I b) from ⟨hw.le,hb.le⟩)
  have hab := lt_of_le_of_ne ha.2 (fun h => by rw [h] at he; exact hb.ne' he)
  refine ⟨a,b,hab,he,hb,rise,fall,?_,?_⟩
  · intro x
    by_cases hx : x ≤ b
    · rw [← he]
      exact rise.lt_iff_lt hx ha.2
    · exact iff_of_false (above x (le_of_not_ge hx)).not_gt (fun h => hx (h.trans hab).le)
  · intro x
    by_cases hx : x ≤ b
    · rw [← he]
      exact rise.lt_iff_lt ha.2 hx
    · exact iff_of_true (above x (le_of_not_ge hx)) (hab.trans_le (le_of_not_ge hx))

end Excess
