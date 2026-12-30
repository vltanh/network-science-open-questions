module

public import MayerRatios.FrontSpreadCube

@[expose] public section

namespace MayerRatios.Front.Cover

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d n : ℕ} {f : Space d → ℝ} {A : Set (Space d)} {L h t : ℝ}

def missing (A : Set (Space d)) (L : ℝ) (x : Space d) :=
  volume.real (closedBall x L \ A)

lemma missing_eq (A : Set (Space d)) (L : ℝ) (x : Space d) :
    (∫ y in Aᶜ, Spread.cubeKernel d L (x-y)) = missing A L x := by
  have he : (fun y => Spread.cubeKernel d L (x-y)) =
      (closedBall x L).indicator (fun _ => 1) := by
    funext y
    have hy : x-y ∈ closedBall (0:Space d) L ↔ y ∈ closedBall x L := by
      rw [mem_closedBall,dist_zero_right,mem_closedBall,dist_comm,dist_eq_norm]
    by_cases hm : y ∈ closedBall x L <;> simp [Spread.cubeKernel,hy,hm]
  rw [he,setIntegral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_one,
    Set.inter_comm]
  rfl

lemma missing_meas (A : Set (Space d)) (L : ℝ) : Measurable (missing A L) := by
  have hm : Measurable (fun q : Space d × Space d => Spread.cubeKernel d L (q.1-q.2)) :=
    (measurable_const.indicator measurableSet_closedBall).comp
      (measurable_fst.sub measurable_snd)
  have hi := (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict Aᶜ)).measurable
  simp_rw [missing_eq] at hi
  exact hi

lemma missing_bound (A : Set (Space d)) (L : ℝ) (x : Space d) :
    missing A L x ≤ volume.real (closedBall (0:Space d) L) := by
  have he : volume.real (closedBall x L) = volume.real (closedBall (0:Space d) L) :=
    congrArg ENNReal.toReal (Measure.addHaar_closedBall_center volume x L)
  exact (measureReal_mono Set.sdiff_subset measure_closedBall_lt_top.ne).trans_eq he

lemma centres_sub (A : Set (Space d)) (L h : ℝ) : centres A L h ⊆ A := fun _ hx => hx.1

end
end MayerRatios.Front.Cover

namespace MayerRatios.Front

open MeasureTheory Cover

/-- Measurability of the set of nearly full patches. -/
theorem centresMeas {d : ℕ} {A : Set (Space d)} (ha : MeasurableSet A) (L h : ℝ) :
    MeasurableSet (centres A L h) := by
  exact ha.inter (measurableSet_lt (missing_meas A L) measurable_const)

end MayerRatios.Front
