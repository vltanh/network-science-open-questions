module

public import MayerRatios.Defs
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace MayerRatios.Tree

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {ι κ : Type} {d : ℕ} {f : Space d → ℝ}

@[simp] lemma level_none (t : Tree ι) : t.level none = 0 := rfl

@[simp] lemma level_some (t : Tree ι) (i : ι) : t.level (some i) = t.depth i := rfl

lemma level_step (t : Tree ι) (i : ι) : t.depth i = t.level (t.parent i) + 1 := t.step i

lemma depth_pos (t : Tree ι) (i : ι) : 0 < t.depth i := by rw [t.level_step]; omega

lemma parent_injective : Function.Injective (Tree.parent (ι := ι)) := by
  intro a b h
  have eq (n : ℕ) (i : ι) (hn : a.depth i = n) : a.depth i = b.depth i := by
    induction n using Nat.strong_induction_on generalizing i with
    | ind n ih =>
      have t := a.level_step i
      rw [h] at t
      rw [b.level_step]
      cases e : b.parent i with
      | none => simpa [e] using t
      | some j =>
        rw [e,level_some] at t
        rw [level_some,t,ih (a.depth j) (by omega) j rfl]
  have u : a.depth = b.depth := funext fun i => eq _ i rfl
  cases a; cases b; congr

instance [Fintype ι] : Fintype (Tree ι) := Fintype.ofInjective _ parent_injective

@[simp] lemma point_none (t : Tree ι) (z : ι → Draw d) : t.point z none = 0 := rfl

lemma point_step (t : Tree ι) (z : ι → Draw d) (i : ι) :
    t.point z (some i) = t.point z (t.parent i) + (z i).1 := by
  rw [point,level_some,level_step,climb]; rfl

lemma draw_prob (hf : Repulsive f) : IsProbabilityMeasure (draw f) := by
  have hp : 0 < mass f := hf.pos
  have h : IsProbabilityMeasure (volume.withDensity (fun u => ENNReal.ofReal (f u / mass f))) := by
    rw [isProbabilityMeasure_iff,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hf.integrable.div_const _)
        (Eventually.of_forall fun u => div_nonneg (hf.nonneg _) hp.le),integral_div]
    rw [show ∫ u, f u = mass f from rfl,div_self hp.ne',ENNReal.ofReal_one]
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0:ℝ) 1)) := by
    simp [isProbabilityMeasure_iff,Real.volume_Icc]
  unfold draw
  infer_instance

lemma sample_prob (ι : Type) [Fintype ι] (hf : Repulsive f) :
    IsProbabilityMeasure (sample ι f) := by
  have := draw_prob hf
  unfold sample
  infer_instance

lemma point_meas (t : Tree ι) (i : Option ι) :
    Measurable (fun z : ι → Draw d => t.point z i) := by
  have h (n : ℕ) (v : Option ι) : Measurable (fun z : ι → Draw d => t.climb z n v) := by
    induction n generalizing v with
    | zero => exact measurable_const
    | succ n ih =>
      cases v with
      | none => exact measurable_const
      | some i => exact (ih _).add (measurable_pi_apply i).fst
  exact h _ _

lemma tag_meas (i : Option ι) : Measurable (fun z : ι → Draw d => tag z i) := by
  cases i with
  | none => exact measurable_const
  | some j => exact (measurable_pi_apply j).snd

lemma pair_meas (t : Tree ι) (hf : Repulsive f) (i j : ι) :
    Measurable (fun z => t.pair f z i j) := by
  have a := ((measurable_pi_apply (X := fun _ : ι => Draw d) i)).snd
  have b := ((measurable_pi_apply (X := fun _ : ι => Draw d) j)).snd
  have measurableSet_const (p : Prop) : MeasurableSet { _z : ι → Draw d | p } := by
    by_cases u : p <;> simp [u]
  unfold pair
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_
    (measurable_const.sub (hf.meas.comp ((t.point_meas _).sub (t.point_meas _)))) measurable_const)
  · exact (measurableSet_const _).inter ((measurableSet_const _).inter (measurableSet_eq_fun a b))
  · exact ((measurableSet_const _).inter (measurableSet_lt a b)).union
      ((measurableSet_const _).inter (measurableSet_lt (tag_meas _) b))

lemma pair_range (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) (i j : ι) :
    0 ≤ t.pair f z i j ∧ t.pair f z i j ≤ 1 := by
  unfold pair
  split
  · norm_num
  split
  · exact ⟨sub_nonneg.mpr (hf.le_one _),sub_le_self _ (hf.nonneg _)⟩
  · norm_num

variable [Fintype ι]

lemma weight_meas (t : Tree ι) (hf : Repulsive f) : Measurable (t.weight f) :=
  Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ => t.pair_meas hf i j

lemma weight_range (t : Tree ι) (hf : Repulsive f) (z : ι → Draw d) :
    0 ≤ t.weight f z ∧ t.weight f z ≤ 1 := by
  have a (i : ι) : 0 ≤ ∏ j, t.pair f z i j :=
    prod_nonneg fun j _ => (t.pair_range hf z i j).1
  exact ⟨prod_nonneg fun i _ => a i,
    prod_le_one₀ (fun i _ => a i) fun i _ => prod_le_one₀
      (fun j _ => (t.pair_range hf z i j).1) (fun j _ => (t.pair_range hf z i j).2)⟩

lemma weight_int (t : Tree ι) (hf : Repulsive f) : Integrable (t.weight f) (sample ι f) := by
  have := sample_prob ι hf
  refine Integrable.of_bound (t.weight_meas hf).aestronglyMeasurable 1 (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (t.weight_range hf _).1]
  exact (t.weight_range hf _).2

lemma integral_range (t : Tree ι) (hf : Repulsive f) :
    0 ≤ t.integralWeight f ∧ t.integralWeight f ≤ 1 := by
  have := sample_prob ι hf
  exact ⟨integral_nonneg fun z => (t.weight_range hf z).1,
    (integral_mono (t.weight_int hf) (integrable_const (1:ℝ))
      (fun z => (t.weight_range hf z).2)).trans (by simp)⟩

end
end MayerRatios.Tree
