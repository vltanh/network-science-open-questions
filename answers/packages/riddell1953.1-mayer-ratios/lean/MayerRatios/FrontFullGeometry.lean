module

public import MayerRatios.FrontDefs
public import MayerRatios.ShoreFolnerCoeff

@[expose] public section

namespace MayerRatios.Front.Full

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ} {A : Set (Space d)} {x : Space d} {L h : ℝ}

lemma ball_volume (x : Space d) (hL : 0 ≤ L) :
    volume.real (closedBall x L) = (2*L)^d := by
  rw [Measure.real]
  erw [Measure.pi_closedBall (fun _ : Fin d => (volume : Measure ℝ)) x hL,ENNReal.toReal_prod]
  simp [hL]

lemma patch_finite (A : Set (Space d)) (x : Space d) (L : ℝ) :
    volume (A ∩ closedBall x L) ≠ ⊤ :=
  measure_ne_top_of_subset Set.inter_subset_right (isCompact_closedBall _ _).measure_ne_top

lemma patch_volume (hL : 0 ≤ L) (hA : MeasurableSet A) (hx : x ∈ centres A L h) :
    (2*L)^d - h < volume.real (A ∩ closedBall x L) ∧
      volume.real (A ∩ closedBall x L) ≤ (2*L)^d := by
  have hv := (isCompact_closedBall x L).measure_ne_top (μ := volume)
  rw [← ball_volume x hL]
  refine ⟨?_,measureReal_mono Set.inter_subset_right hv⟩
  have he := measureReal_sdiff (μ := volume) Set.inter_subset_right
    (hA.inter measurableSet_closedBall) hv
  rw [show closedBall x L \ (A ∩ closedBall x L) = closedBall x L \ A by grind] at he
  exact sub_lt_comm.mp (he ▸ hx.2 : volume.real (closedBall x L) -
    volume.real (A ∩ closedBall x L) < h)

/-- Under translation by u, only the outer shell and a translate of the holes can be lost. -/
lemma shift_loss (hx : x ∈ centres A L h) (u : Space d) (hu : ‖u‖ ≤ L) :
    volume.real (Shore.Coverage.lost (A ∩ closedBall x L) u) ≤
      (2*L)^d - (2*(L-‖u‖))^d + h := by
  let S := closedBall x L \ closedBall x (L-‖u‖)
  let M := (fun y => y+u) ⁻¹' (closedBall x L \ A)
  have hsub : Shore.Coverage.lost (A ∩ closedBall x L) u ⊆ S ∪ M := by
    rintro y ⟨⟨_,hy⟩,h'⟩
    by_cases hi : y ∈ closedBall x (L-‖u‖)
    · have hy' : y + u ∈ closedBall x L := by
        rw [mem_closedBall]
        refine (dist_triangle _ y _).trans ?_
        rw [add_comm y u,dist_add_self_left]
        exact add_le_of_le_tsub_left_of_le hu (mem_closedBall.mp hi)
      exact .inr ⟨hy',fun h => h' ⟨h,hy'⟩⟩
    exact .inl ⟨hy,hi⟩
  have hv := (isCompact_closedBall x L).measure_ne_top (μ := volume)
  have hm : volume M = volume (closedBall x L \ A) := measure_preimage_add_right _ _ _
  have hf : volume (S ∪ M) ≠ ⊤ := measure_union_ne_top
    (measure_ne_top_of_subset Set.sdiff_subset hv) (by
      rw [hm]
      exact measure_ne_top_of_subset Set.sdiff_subset hv)
  refine ((measureReal_mono hsub hf).trans (measureReal_union_le _ _)).trans ?_
  have hs : volume.real S = (2*L)^d - (2*(L-‖u‖))^d := by
    unfold S
    rw [measureReal_sdiff (closedBall_subset_closedBall (sub_le_self L (norm_nonneg u)))
      measurableSet_closedBall hv,ball_volume x ((norm_nonneg u).trans hu),
      ball_volume x (sub_nonneg.mpr hu)]
  rw [hs,show volume.real M = volume.real (closedBall x L \ A) by
    rw [Measure.real,hm,Measure.real]]
  exact add_le_add le_rfl hx.2.le

end
end MayerRatios.Front.Full
