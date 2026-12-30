module

public import MayerRatios.FrontDefs
public import MayerRatios.ScreenNear

@[expose] public section

namespace MayerRatios.Front.Spread

open Filter Topology MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ} {f g : Space d → ℝ} {B : Set (Space d)} {r k : ℝ}

def step (f g : Space d → ℝ) (x : Space d) := ∫ y, f (x-y) * g y

lemma step_meas (hf : Repulsive f) (hg : Measurable g) : Measurable (step f g) := by
  have hm : Measurable (fun q : Space d × Space d => f (q.1-q.2)*g q.2) :=
    (hf.meas.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma step_int (hf : Repulsive f) (hg : Gate g) (x : Space d) :
    Integrable (fun y => f (x-y) * g y) := by
  have hm : Measurable (fun y => f (x-y) * g y) :=
    (hf.meas.comp (measurable_const.sub measurable_id)).mul hg.meas
  exact (hf.integrable.comp_sub_left x).mono_nonneg hm.aestronglyMeasurable
    (.of_forall fun _ => mul_nonneg (hf.nonneg _) (hg.nonneg _))
    (.of_forall fun _ => mul_le_of_le_one_right (hf.nonneg _) (hg.le_one _))

lemma step_nonneg (hf : Repulsive f) (hg : Gate g) (x : Space d) :
    0 ≤ step f g x :=
  integral_nonneg fun _ => mul_nonneg (hf.nonneg _) (hg.nonneg _)

lemma step_bound (hf : Repulsive f) (hg : Gate g) (x : Space d) :
    step f g x ≤ mass f := by
  exact (integral_mono (step_int hf hg x) (hf.integrable.comp_sub_left x)
    (fun _ => mul_le_of_le_one_right (hf.nonneg _) (hg.le_one _))).trans_eq
      (integral_sub_left_eq_self f volume x)

lemma step_twice_int (hf : Repulsive f) (hg : Gate g) (x : Space d) :
    Integrable (fun y => f (x-y) * step f g y) := by
  have hm : Measurable (fun y => f (x-y) * step f g y) :=
    (hf.meas.comp (measurable_const.sub measurable_id)).mul (step_meas hf hg.meas)
  exact ((hf.integrable.comp_sub_left x).mul_const (mass f)).mono_nonneg
    hm.aestronglyMeasurable
    (.of_forall fun y => mul_nonneg (hf.nonneg _) (step_nonneg hf hg y))
    (.of_forall fun y => mul_le_mul_of_nonneg_left (step_bound hf hg y) (hf.nonneg _))

private def pair (f g : Space d → ℝ) (x y z : Space d) :=
  f (x-y) * (f (y-z) * g z)

private lemma pair_int (hf : Repulsive f) (hg : Gate g) (x : Space d) :
    Integrable (Function.uncurry (pair f g x)) (volume.prod volume) := by
  have hm : Measurable (Function.uncurry (pair f g x)) :=
    (hf.meas.comp (measurable_const.sub measurable_fst)).mul
      ((hf.meas.comp (measurable_fst.sub measurable_snd)).mul (hg.meas.comp measurable_snd))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact .of_forall fun y => (step_int hf hg y).const_mul (f (x-y))
  refine (step_twice_int hf hg x).congr (.of_forall fun y => ?_)
  dsimp only
  rw [step,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  exact (Real.norm_of_nonneg (mul_nonneg (hf.nonneg (x-y))
    (mul_nonneg (hf.nonneg (y-z)) (hg.nonneg z)))).symm

private lemma pair_fiber (hf : Repulsive f) (g : Space d → ℝ) (x z : Space d) :
    (∫ y, pair f g x y z) = (∫ v, f v * f (v+(z-x))) * g z := by
  rw [← integral_add_right_eq_self (fun y => pair f g x y z) z,← integral_mul_const]
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only [pair]
  rw [add_sub_cancel_right,show x - (v+z) = -(v+(z-x)) by abel,hf.even]
  ring

lemma gate_int (hg : Gate g) (x : Space d) (r : ℝ) : IntegrableOn g (closedBall x r) :=
  IntegrableOn.of_bound measure_closedBall_lt_top hg.meas.aestronglyMeasurable 1
    (.of_forall fun y => by rw [Real.norm_of_nonneg (hg.nonneg _)]; exact hg.le_one _)

/-- A lower bound on the correlation of a kernel gives a two-step lower bound
for every measurable weight between zero and one. -/
lemma twice (hf : Repulsive f) (hg : Gate g) (x : Space d)
    (h : ∀ b : Space d, ‖b‖ ≤ r → k ≤ ∫ u, f u * f (u+b)) :
    k * (∫ z in closedBall x r, g z) ≤ step f (step f g) x := by
  have hi := pair_int hf hg x
  have he : step f (step f g) x = ∫ z, ∫ y, pair f g x y z := by
    rw [← integral_integral_swap hi]
    unfold step pair
    simp_rw [integral_const_mul]
  rw [he,← integral_const_mul]
  have hn : ∀ z y, 0 ≤ pair f g x y z := fun _ _ => mul_nonneg (hf.nonneg _)
    (mul_nonneg (hf.nonneg _) (hg.nonneg _))
  have hi' : Integrable (fun z => ∫ y, pair f g x y z) := hi.integral_prod_right
  refine le_trans ?_ (setIntegral_le_integral (s := closedBall x r) hi'
    (.of_forall fun z => integral_nonneg (hn z)))
  apply setIntegral_mono_on ((gate_int hg x r).const_mul k) hi'.integrableOn
    measurableSet_closedBall
  intro z hz
  rw [pair_fiber hf]
  exact mul_le_mul_of_nonneg_right (h _ (by rwa [mem_closedBall,dist_eq_norm] at hz))
    (hg.nonneg _)

end
end MayerRatios.Front.Spread
