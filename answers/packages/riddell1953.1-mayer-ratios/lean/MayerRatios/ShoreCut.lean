module

public import MayerRatios.ShoreSplit
public import MayerRatios.ShoreAverageCrossing

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f v g : Space d → ℝ} {z t : ℝ} {A D E : Set (Space d)}

structure Region (A : Set (Space d)) : Prop where
  meas : MeasurableSet A
  fin : volume A ≠ ⊤

lemma Region.restrict (ha : Region A) : IsFiniteMeasure (volume.restrict A) :=
  isFiniteMeasure_restrict.mpr ha.fin

lemma Region.unit (ha : Region A) : Field (mask A) := maskField ha.meas ha.fin

lemma Region.subset (hd : Region D) (ha : MeasurableSet A) (hs : A ⊆ D) : Region A :=
  ⟨ha, ne_top_of_le_ne_top hd.fin (measure_mono hs)⟩

lemma Region.diff (hd : Region D) (ha : MeasurableSet A) : Region (D \ A) :=
  hd.subset (hd.meas.diff ha) Set.sdiff_subset

def flat (A : Set (Space d)) (z : ℝ) (x : Space d) := z * mask A x

lemma Region.flat (ha : Region A) (hz : 0 ≤ z) : Field (Shore.flat A z) :=
  ha.unit.times hz

lemma flat_le (A : Set (Space d)) (hz : 0 ≤ z) (x : Space d) : flat A z x ≤ z :=
  mul_le_of_le_one_right hz (maskLimits A x).2

def Z (f : Space d → ℝ) (A : Set (Space d)) (z : ℝ) := part f (flat A z)

lemma Z_pos (hf : Repulsive f) (ha : Region A) (hz : 0 ≤ z) : 0 < Z f A z :=
  Fields.part_pos hf (ha.flat hz)

lemma logZ (f : Space d → ℝ) (A : Set (Space d)) (t : ℝ) :
    Real.log (Z f A (Real.exp t)) = logPartition f A t :=
  congrArg Real.log (partMask f A t)

lemma exp_bound (hf : Repulsive f) (hv : Field v) (hg : Field g)
    (hle : v ≤ g) (hmax : ∀ x, g x ≤ z) :
    Real.exp (-(∫ x, g x - v x)) * part f g ≤ part f v := by
  have h := (partCompare hf hv hg hle hmax).2
  rw [← Real.log_le_log_iff (mul_pos (Real.exp_pos _) (Fields.part_pos hf hg)) (Fields.part_pos hf hv),
    Real.log_mul (Real.exp_pos _).ne' (Fields.part_pos hf hg).ne',Real.log_exp]
  linarith

lemma change_int (A : Set (Space d)) (ha : MeasurableSet A) (v : Space d → ℝ)
    (z : ℝ) :
    (∫ y, flat A z y - flat A z y * v y) = z * ∫ y in A, 1 - v y := by
  rw [← maskIntegral ha (fun y => 1 - v y), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  unfold flat
  ring

lemma compare_exp (hf : Repulsive f) (ha : Region A) (hz : 0 ≤ z) (x : Space d) :
    Real.exp (-(z * Averaging.potential f A x)) * Z f A z ≤ part f (blocked f (flat A z) x) := by
  have hv := ha.flat hz
  have he := exp_bound hf (Fields.blocked_field hf hv x) hv (Fields.blocked_le hf hv x) (flat_le A hz)
  unfold blocked at he
  rw [change_int A ha.meas (fun y => 1 - f (x-y))] at he
  simpa only [sub_sub_cancel] using! he

def loss (f : Space d → ℝ) (A : Set (Space d)) (Y : Scene d) :=
  ∫ x in A, 1 - avail f Y x

lemma loss_joint (hf : Repulsive f) (ha : Region A)
    (μ : Measure (Scene d)) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry fun Y x => 1 - avail f Y x) (μ.prod (volume.restrict A)) := by
  have := ha.restrict
  refine meas_int_finite (measurable_const.sub (avail_meas hf measurable_fst measurable_snd))
    (M:=1) fun ⟨Y,x⟩ => ?_
  change |1 - avail f Y x| ≤ 1
  rw [abs_of_nonneg (sub_nonneg.mpr (availLimits hf Y x).2)]
  exact sub_le_self _ (availLimits hf Y x).1

lemma loss_integral (hf : Repulsive f) (ha : Region A) (he : Region E) (hz : 0 ≤ z) :
    (∫ Y, loss f A Y ∂ensemble f (mask E) z) ≤ z * crossing f A E * Z f E z := by
  have := ensembleFinite hf he.unit hz
  unfold loss
  rw [integral_integral_swap (f := fun Y x => 1 - avail f Y x) (loss_joint hf ha (ensemble f (mask E) z)), crossing, ← integral_const_mul,
    ← integral_mul_const]
  refine integral_mono (loss_joint hf ha (ensemble f (mask E) z)).integral_prod_right
    (((Averaging.potential_int hf E ha.fin).const_mul z).mul_const _) fun x => ?_
  have hi : Integrable (fun Y => avail f Y x) (ensemble f (mask E) z) := by
    refine meas_int_finite (avail_meas hf measurable_id measurable_const) (M:=1) fun Y => ?_
    rw [abs_of_nonneg (availLimits hf Y x).1]
    exact (availLimits hf Y x).2
  rw [integral_sub (integrable_const _) hi, ensembleIntegral hf he.unit hz,
    ensembleAvail hf he.unit hz]
  have hk := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(z*Averaging.potential f E x)))
    (Z_pos hf he hz).le).trans (compare_exp hf he hz x)
  change Z f E z - part f (blocked f (flat E z) x) ≤ z*Averaging.potential f E x*Z f E z
  linarith

lemma damp_int (hf : Repulsive f) (hv : Field v)
    (μ : Measure (Scene d)) [IsFiniteMeasure μ] :
    Integrable (fun Y => part f (damp f Y v)) μ := by
  refine meas_int_finite (M := Real.exp (∫ x, v x)) (measurablePart hf (damp_meas hf hv.meas)) fun Y => ?_
  rw [abs_of_pos (Fields.part_pos hf (dampField hf hv Y))]
  exact part_le_of_le hf (dampField hf hv Y) hv (damp_le hf hv Y)

lemma join_integral (hf : Repulsive f) (ha : Region A) (hd : Region D) (hs : A ⊆ D)
    (hz : 0 ≤ z) :
    (∫ Y, part f (damp f Y (flat A z)) ∂ensemble f (mask (D \ A)) z) = Z f D z := by
  rw [combine hf (ha.flat hz) (hd.diff ha.meas).unit hz]
  refine congrArg (part f) ?_
  funext x
  by_cases hx : x ∈ A
  · simp [flat, hx, hs hx]
  by_cases hy : x ∈ D <;> simp [flat, hx, hy]

lemma join_point (hf : Repulsive f) (ha : Region A) (hz : 0 ≤ z) (Y : Scene d) (c : ℝ) :
    ((c+1)*1 - z * loss f A Y) * (Real.exp (-c) * Z f A z) ≤
      part f (damp f Y (flat A z)) := by
  have hv := ha.flat hz
  have h := exp_bound hf (dampField hf hv Y) hv (damp_le hf hv Y) (flat_le A hz)
  unfold damp at h
  rw [change_int A ha.meas (avail f Y)] at h
  refine le_trans ?_ h
  change _ ≤ Real.exp (-(z * loss f A Y)) * Z f A z
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Z_pos hf ha hz).le
  calc
    _ ≤ Real.exp (c - z * loss f A Y) * Real.exp (-c) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (c - z * loss f A Y)])
        (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- The defect of additivity is at most the interaction across the cut. -/
theorem join_bound (hf : Repulsive f) (ha : Region A) (hd : Region D) (hs : A ⊆ D)
    (hz : 0 ≤ z) :
    Real.log (Z f A z) + Real.log (Z f (D \ A) z) - Real.log (Z f D z) ≤
      z^2 * crossing f A (D \ A) := by
  let E := D \ A
  have he := hd.diff ha.meas
  let c := z^2 * crossing f A E
  let μ := ensemble f (mask E) z
  have hμ : IsFiniteMeasure μ := ensembleFinite hf he.unit hz
  have hi : Integrable (loss f A) μ := (loss_joint hf ha μ).integral_prod_left
  have hl := integral_mono
    (((integrable_const (1:ℝ) (μ:=μ)).const_mul (c+1) |>.sub
      (hi.const_mul z)).mul_const (Real.exp (-c) * Z f A z))
    (damp_int hf (ha.flat hz) μ) (fun Y => join_point hf ha hz Y c)
  simp only [Pi.sub_apply] at hl
  rw [integral_mul_const, integral_sub ((integrable_const _).const_mul _) (hi.const_mul z),
    integral_const_mul, integral_const_mul, join_integral hf ha hd hs hz,
    ensembleIntegral hf he.unit hz] at hl
  have hr : Z f E z ≤ (c+1)*Z f E z - z * ∫ Y, loss f A Y ∂μ := by
    have hh := mul_le_mul_of_nonneg_left (loss_integral hf ha he hz) hz
    change z * (∫ Y, loss f A Y ∂μ) ≤ z*(z*crossing f A E*Z f E z) at hh
    unfold c
    linarith
  have hp := (mul_le_mul_of_nonneg_right hr
    (mul_pos (Real.exp_pos _) (Z_pos hf ha hz)).le).trans hl
  have he' := Z_pos hf he hz
  have ha' := Z_pos hf ha hz
  have hk := Real.log_le_log (mul_pos he' (mul_pos (Real.exp_pos _) ha')) hp
  rw [Real.log_mul he'.ne' (mul_pos (Real.exp_pos _) ha').ne',
      Real.log_mul (Real.exp_pos _).ne' ha'.ne', Real.log_exp] at hk
  change Real.log (Z f A z) + Real.log (Z f E z) - Real.log (Z f D z) ≤ c
  change Real.log (Z f E z) + (-c + Real.log (Z f A z)) ≤ Real.log (Z f D z) at hk
  linarith

end
end MayerRatios.Shore
