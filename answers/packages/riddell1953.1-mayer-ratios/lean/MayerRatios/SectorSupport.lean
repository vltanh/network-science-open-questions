module

public import MayerRatios.SectorWeak
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section

namespace MayerRatios.Sector

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {a : ℝ}

lemma left_open (a : ℝ) : IsOpen {μ : Laws | 0 < law μ (Set.Iio a)} := by
  have h : IsOpen {x : Set.Icc (1:ℝ) 2 | x.val < a} :=
    isOpen_lt continuous_subtypeVal continuous_const
  have hv (μ : Laws) : law μ (Set.Iio a) =
      (μ : Measure _) {x : Set.Icc (1:ℝ) 2 | x.val < a} :=
    Measure.map_apply measurable_subtypeVal measurableSet_Iio
  simp_rw [hv]
  refine isOpen_iff_mem_nhds.mpr fun μ hμ => ?_
  exact eventually_lt_of_lt_liminf (hμ.trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id h))

lemma left_dense (ha : 1 < a) : Dense {μ : Laws | 0 < law μ (Set.Iio a)} := by
  refine dense_iff_inter_open.mpr fun U ho hu => ?_
  obtain ⟨_,_,_,μ,hμ,_⟩ := nearPair ho hu
  obtain ⟨X,hX,h⟩ := hμ.exists
  exact ⟨μ X,hX,h.trans_le (measure_mono (Set.singleton_subset_iff.mpr ha))⟩

lemma typicalLaw : ∀ᶠ μ : Laws in residual _, Thresholds 1 (law μ) := by
  have h : ∀ᶠ μ : Laws in residual _,
      ∀ n : ℕ, 0 < law μ (Set.Iio (1 + 1/((n:ℝ)+1))) := by
    refine eventually_countable_forall.mpr fun n => ?_
    exact residual_of_dense_open (left_open _) (left_dense (by simp; positivity))
  filter_upwards [h] with μ hμ
  have hf : Measurable (fun x : Set.Icc (1:ℝ) 2 => x.val) := measurable_subtypeVal
  refine ⟨zero_lt_one,Measure.isProbabilityMeasure_map_iff hf.aemeasurable |>.mpr
    (by infer_instance),?_,?_⟩
  · apply (ae_map_iff hf.aemeasurable (by exact measurableSet_Icc)).mpr
    exact Eventually.of_forall fun x => by simp
  intro b hb
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
  exact (hμ n).trans_le (measure_mono (Set.Iio_subset_Iio (by linarith)))

end
end MayerRatios.Sector
