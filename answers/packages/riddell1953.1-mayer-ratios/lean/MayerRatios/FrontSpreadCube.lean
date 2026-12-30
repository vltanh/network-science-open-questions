module

public import MayerRatios.FrontSpreadKernel

@[expose] public section

namespace MayerRatios.Front.Spread

open Filter Topology MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ} {f g : Space d → ℝ} {B : Set (Space d)} {r k : ℝ}

def cubeKernel (d : ℕ) (r : ℝ) : Space d → ℝ :=
  (closedBall 0 r).indicator (fun _ => (1:ℝ))

lemma cube_mass (x : Space d) (hr : 0 < r) :
    0 < volume.real (closedBall x r) :=
  ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x hr).ne'
    measure_closedBall_lt_top.ne

private lemma cube_repulsive (d : ℕ) (hr : 0 < r) :
    Repulsive (cubeKernel d r) := by
  unfold cubeKernel
  refine ⟨measurable_const.indicator measurableSet_closedBall,?_,
    Set.indicator_nonneg fun _ _ => zero_le_one,
    Set.indicator_le_self' fun _ _ => zero_le_one,?_,?_⟩
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)
  · intro x
    simp [Set.indicator,mem_closedBall]
  rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_one]
  exact cube_mass _ hr

lemma cube_step (r : ℝ) (g : Space d → ℝ) (x : Space d) :
    step (cubeKernel d r) g x = ∫ y in closedBall x r, g y := by
  rw [step,← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he : x-y ∈ closedBall (0:Space d) r ↔ y ∈ closedBall x r := by
    rw [mem_closedBall,dist_zero_right,mem_closedBall,dist_comm,dist_eq_norm]
  by_cases hy : y ∈ closedBall x r <;> simp [cubeKernel,he,hy]

private lemma halfway (b u : Space d) (hb : ‖b‖ ≤ 3/2*r)
    (hu : u ∈ closedBall (midpoint ℝ (0:Space d) (-b)) (r/4)) :
    u ∈ closedBall (0:Space d) r ∧ u+b ∈ closedBall (0:Space d) r := by
  let m := midpoint ℝ (0:Space d) (-b)
  have hl : dist u 0 ≤ r := by
    apply (dist_triangle u m 0).trans
    rw [show dist m 0 = _ from dist_midpoint_left (𝕜 := ℝ) (0:Space d) (-b),
      Real.norm_two,dist_zero_left,norm_neg]
    linarith only [mem_closedBall.mp hu,hb]
  have hr : dist u (-b) ≤ r := by
    apply (dist_triangle u m (-b)).trans
    rw [show dist m (-b) = _ from dist_midpoint_right (𝕜 := ℝ) (0:Space d) (-b),
      Real.norm_two,dist_zero_left,norm_neg]
    linarith only [mem_closedBall.mp hu,hb]
  rw [dist_eq_norm,sub_neg_eq_add] at hr
  exact ⟨hl,by rwa [mem_closedBall,dist_zero_right]⟩

private lemma cube_overlap (hr : 0 < r) (b : Space d) (hb : ‖b‖ ≤ 3/2*r) :
    volume.real (closedBall (0:Space d) (r/4)) ≤
      ∫ u, cubeKernel d r u * cubeKernel d r (u+b) := by
  let m := midpoint ℝ (0:Space d) (-b)
  let K := closedBall m (r/4)
  have he : volume.real K = volume.real (closedBall (0:Space d) (r/4)) :=
    congrArg ENNReal.toReal (Measure.addHaar_closedBall_center volume m (r/4))
  have hk := cube_repulsive d hr
  have hi : Integrable (fun u => cubeKernel d r u * cubeKernel d r (u+b)) := by
    refine hk.integrable.mono_nonneg
      (hk.meas.mul (hk.meas.comp (measurable_id.add_const b))).aestronglyMeasurable
      (.of_forall fun _ => mul_nonneg (hk.nonneg _) (hk.nonneg _)) ?_
    exact .of_forall fun _ => mul_le_of_le_one_right (hk.nonneg _) (hk.le_one _)
  rw [← he,← integral_indicator_one (s := K) measurableSet_closedBall]
  apply integral_mono
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne)) hi
  intro u
  by_cases hu : u ∈ K
  · obtain ⟨h₁,h₂⟩ := halfway b u hb hu
    rw [Set.indicator_of_mem hu]
    change (1:ℝ) ≤ _
    simp [cubeKernel,h₁,h₂]
  rw [Set.indicator_of_notMem hu]
  exact mul_nonneg (hk.nonneg _) (hk.nonneg _)

/-- Pairing steps with range r gives positive weight up to range 3r/2. -/
lemma cube_twice (hr : 0 < r) (hg : Gate g) (x : Space d) :
    volume.real (closedBall (0:Space d) (r/4)) *
        (∫ y in closedBall x (3/2*r), g y) ≤
      ∫ y in closedBall x r, ∫ u in closedBall y r, g u := by
  have h := twice (cube_repulsive d hr) hg x (cube_overlap hr)
  rw [cube_step] at h
  simp_rw [cube_step] at h
  exact h

lemma cube_integral_int (hr : 0 < r) (hg : Gate g) (x : Space d) :
    IntegrableOn (fun y => ∫ u in closedBall y r, g u) (closedBall x r) := by
  have hk := cube_repulsive d hr
  have hi : IntegrableOn (step (cubeKernel d r) g) (closedBall x r) :=
    IntegrableOn.of_bound measure_closedBall_lt_top
      (step_meas hk hg.meas).aestronglyMeasurable (mass (cubeKernel d r))
      (.of_forall fun y => by
        rw [Real.norm_of_nonneg (step_nonneg hk hg y)]
        exact step_bound hk hg y)
  exact hi.congr_fun (fun y _ => cube_step r g y) measurableSet_closedBall

end
end MayerRatios.Front.Spread
