module

public import Entrance.ReflectedLaw

@[expose] public section
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical NNReal ENNReal
noncomputable section

namespace Entrance
namespace Wiener

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {B : Ω → ℝ → ℝ} {T : Ω → ℕ → ℝ} {c : ℕ → ℝ} {u v z a : ℝ}

open Driver

theorem gaussian_tail (m y : ℝ) (hu : 0 < u) :
    (gaussianReal m ⟨u,hu.le⟩).real (Set.Ioi y) = normalTail ((y-m)/Real.sqrt u) := by
  have h : HasLaw id (gaussianReal m ⟨u,hu.le⟩) (gaussianReal m ⟨u,hu.le⟩) := HasLaw.id
  have hm := (gaussianReal_div_const (gaussianReal_sub_const h m) (Real.sqrt u)).map_eq
  have he : NNReal.mk u hu.le / NNReal.mk ((Real.sqrt u)^2) (sq_nonneg _) = 1 := by
    ext
    simp [Real.sq_sqrt hu.le, div_self hu.ne']
  change _ = gaussianReal ((m-m)/Real.sqrt u)
    (NNReal.mk u hu.le / NNReal.mk ((Real.sqrt u)^2) (sq_nonneg _)) at hm
  rw [he, sub_self, zero_div] at hm
  rw [← standard_tail, ← hm, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext w
  simp [div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hu)]

theorem line_tail (h : DriverLaw μ B T c) (a z : ℝ) (hu : 0 < u) :
    μ.real {ω | z < line B a ω u} = normalTail ((z+a*u)/Real.sqrt u) := by
  have hl := line_law h hu.le a
  rw [← sub_neg_eq_add z, ← gaussian_tail _ _ hu, ← hl.map_eq,
    map_measureReal_apply (line_meas h a u) measurableSet_Ioi]
  rfl

theorem line_bound (h : DriverLaw μ B T c) (a : ℝ) (ω : Ω) (u : ℝ) :
    BddAbove (line B a ω '' Set.Icc 0 u) :=
  isCompact_Icc.bddAbove_image (line_cont h _ _).continuousOn

theorem line_peak_meas (h : DriverLaw μ B T c) (a : ℝ) (hu : 0 ≤ u) :
    Measurable (peak (line B a) u) :=
  measurable_peak hu (fun ω => line_bound h a ω u) (fun w _ => line_meas h a w)
    (fun ω _ _ => (line_cont h a ω).continuousWithinAt)

theorem line_strict [IsProbabilityMeasure μ] (h : DriverLaw μ B T c) (a : ℝ)
    (hu : 0 < u) (hz : 0 < z) :
    μ.real {ω | z < peak (line B a) u ω} = reflected a z u := by
  let H := crosses (line B a) z u
  let F := {ω | z - line B a ω u ∈ Set.Ioi 0}
  have hc : ∀ᵐ ω ∂μ, ContinuousAt (balance a (Set.Ioi 0)) (line B a ω u-z) := by
    filter_upwards [atomless h hu a z] with ω hn
    apply continuous_balance
    · exact compare_near continuousAt_id rfl (sub_ne_zero.mpr hn)
    · exact compare_near continuousAt_neg rfl (neg_ne_zero.mpr (sub_ne_zero.mpr hn))
  have hp := reflect_integral h measurableSet_Ioi (Set.Subset.refl (Set.Ioi 0)) hu hz hc
  rw [gaussian_tail _ _ hu, zero_sub, neg_sub] at hp
  have hf : MeasurableSet F := measurableSet_lt measurable_const
    (measurable_const.sub (line_meas h _ _))
  have hd : μ.real (H \ F) = μ.real {ω | z < line B a ω u} := by
    apply measureReal_congr
    filter_upwards [atomless h hu a z] with ω hn
    constructor
    · rintro ⟨_, hw⟩
      exact lt_of_le_of_ne (le_of_not_gt fun hx => hw (sub_pos.mpr hx)) (Ne.symm hn)
    · intro hx
      exact ⟨⟨u,⟨hu.le,le_rfl⟩,hx⟩, fun hw => (not_lt_of_ge (le_of_lt hx)) (sub_pos.mp hw)⟩
  rw [peak_event hu.le (fun ω => line_bound h a ω u), ← measureReal_inter_add_sdiff hf,
    hd, hp, line_tail h _ _ hu, add_comm]
  rfl

theorem line_closed [IsProbabilityMeasure μ] (h : DriverLaw μ B T c) (a : ℝ)
    (hu : 0 < u) (hz : 0 < z) :
    μ.real {ω | z ≤ peak (line B a) u ω} = reflected a z u := by
  refine le_antisymm ?_ ?_
  · have hc := (normalTailShape u hu).2.1
    have ht : Continuous (fun w => reflected a w u) :=
      (hc.comp (continuous_id.add continuous_const)).add
        (Continuous.mul (by fun_prop) (hc.comp (continuous_id.sub continuous_const)))
    apply ge_of_tendsto (ht.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds
      (s := Set.Iio z)))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hz)] with x hx hxp
    rw [← line_strict h a hu hxp]
    exact measureReal_mono fun ω hω => lt_of_lt_of_le hx hω
  · rw [← line_strict h a hu hz]
    exact measureReal_mono fun ω hω => (show z < peak (line B a) u ω from hω).le

end Wiener
end Entrance
