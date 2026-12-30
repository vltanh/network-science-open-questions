module

public import MayerRatios.ShoreFieldBase

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology Finset MeasureTheory Fields
open scoped Classical
noncomputable section

/-- Measurable families of fields give measurable partition functions. -/
theorem measurablePart {d : ℕ} {f : Space d → ℝ} (hf : Repulsive f)
    {X : Type} [MeasurableSpace X] {v : X → Space d → ℝ}
    (hv : Measurable (Function.uncurry v)) :
    Measurable (fun x => part f (v x)) := by
  exact Measurable.tsum (f := fun n x => coeff f (v x) n) (coeff_meas hf hv)

/-- The partition function lies between the empty term and the ideal gas. -/
theorem partRange {d : ℕ} {f v : Space d → ℝ} (hf : Repulsive f) (hv : Field v) :
    1 ≤ part f v ∧ part f v ≤ Real.exp (∫ x, v x) := by
  have hs := coeff_sum hf hv
  constructor
  · rw [← coeff_zero f v]
    exact hs.summable.le_tsum 0 (fun n _ => (coeff_range hf hv n).1)
  rw [Real.exp_eq_exp_ℝ]
  exact hasSum_le (fun n => (coeff_range hf hv n).2) hs
    (NormedSpace.expSeries_div_hasSum_exp _)

namespace Fields

variable {d : ℕ} {f v h : Space d → ℝ} {t s : ℝ}

lemma part_pos (hf : Repulsive f) (hv : Field v) : 0 < part f v :=
  zero_lt_one.trans_le (partRange hf hv).1

lemma blocked_family (hf : Repulsive f) (hv : Measurable v) :
    Measurable (Function.uncurry (blocked f v)) :=
  (hv.comp measurable_snd).mul (measurable_const.sub (hf.meas.comp
    (measurable_fst.sub measurable_snd)))

lemma blocked_le (hf : Repulsive f) (hv : Field v) (x : Space d) : blocked f v x ≤ v :=
  fun y => mul_le_of_le_one_right (hv.nonneg y) (sub_le_self _ (hf.nonneg _))

lemma blocked_field (hf : Repulsive f) (hv : Field v) (x : Space d) :
    Field (blocked f v x) := by
  have hm : Measurable (blocked f v x) :=
    (blocked_family hf hv.meas).comp (measurable_const.prodMk measurable_id)
  have hn (y) : 0 ≤ blocked f v x y := mul_nonneg (hv.nonneg _) (sub_nonneg.mpr (hf.le_one _))
  refine ⟨hm,hn,hv.int.mono' hm.aestronglyMeasurable (.of_forall fun y => ?_)⟩
  rw [Real.norm_of_nonneg (hn y)]
  exact blocked_le hf hv x y

/-- Affine path of fields with initial value v and direction h. -/
def line (v h : Space d → ℝ) (t : ℝ) (x : Space d) := v x + t*h x

lemma line_meas (hv : Field v) (hh : Field h) (t : ℝ) : Measurable (line v h t) :=
  hv.meas.add (measurable_const.mul hh.meas)

lemma line_field (hv : Field v) (hh : Field h) (ht : 0 ≤ t) : Field (line v h t) :=
  ⟨line_meas hv hh t,fun x => add_nonneg (hv.nonneg x) (mul_nonneg ht (hh.nonneg x)),
    hv.int.add (hh.int.const_mul t)⟩

lemma line_mono (v : Space d → ℝ) (hh : Field h) (ht : s ≤ t) : line v h s ≤ line v h t :=
  fun x => add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (hh.nonneg x))

lemma line_abs (hv : Field v) (hh : Field h) (ht : |s| ≤ t) (x : Space d) :
    |line v h s x| ≤ line v h t x := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (hv.nonneg x),abs_of_nonneg (hh.nonneg x)]
  exact line_mono v hh ht x

end Fields

end
end MayerRatios.Shore
