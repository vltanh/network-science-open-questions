module

public import MayerRatios.ShoreFieldSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology Finset MeasureTheory Fields
open scoped Classical
noncomputable section

/-- Differentiation in a nonnegative direction singles out one point. -/
theorem partPath {d : ℕ} {f v h : Space d → ℝ} (hf : Repulsive f)
    (hv : Field v) (hh : Field h) :
    let P := fun t : ℝ => part f (fun x => v x + t*h x)
    ContinuousOn P (Set.Ici 0) ∧
      ∀ t : ℝ, 0 < t → HasDerivAt P (response f (fun x => v x + t*h x) h) t := by
  intro P
  refine ⟨fun t ht => ?_,fun t ht => path_derivative hf hv hh ht⟩
  have ht' : 0 ≤ t := ht
  have hu : t < t+1 := by linarith
  refine (segment_cont hf hv hh (ht'.trans hu.le) t ⟨ht',hu.le⟩).mono_of_mem_nhdsWithin ?_
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hu))

namespace Fields

variable {d : ℕ} {f v g h : Space d → ℝ}

lemma difference (hv : Field v) (hg : Field g) (hle : v ≤ g) : Field (g-v) :=
  ⟨hg.meas.sub hv.meas,fun x => sub_nonneg.mpr (hle x),hg.int.sub hv.int⟩

lemma response_int (hf : Repulsive f) (hv : Field v) (hh : Field h) :
    Integrable (fun x => h x * part f (blocked f v x)) volume := by
  have hm := measurablePart hf (blocked_family hf hv.meas)
  refine (hh.int.mul_const (part f v)).mono' (hh.meas.mul hm).aestronglyMeasurable
    (.of_forall fun x => ?_)
  have hb := blocked_field hf hv x
  rw [Real.norm_of_nonneg (mul_nonneg (hh.nonneg _) (part_pos hf hb).le)]
  exact mul_le_mul_of_nonneg_left (part_mono hf hb hv (blocked_le hf hv x)) (hh.nonneg _)

/-- The variation of log Z equals the insertion integral at an intermediate field. -/
lemma log_mean (hf : Repulsive f) (hv : Field v) (hg : Field g) (hle : v ≤ g) :
    ∃ w, Field w ∧ v ≤ w ∧ w ≤ g ∧
      Real.log (part f g) - Real.log (part f v) = response f w (g-v) / part f w := by
  have hh := difference hv hg hle
  let w := line v (g-v)
  have he : w 1 = g := by ext x; simp [w,line]
  have hb : w 0 = v := by ext x; simp [w,line]
  have hd := partPath hf hv hh
  have hc : ContinuousOn (fun t => Real.log (part f (w t))) (Set.Icc 0 1) :=
    (hd.1.mono Set.Icc_subset_Ici_self).log
      (fun t ht => (part_pos hf (line_field hv hh ht.1)).ne')
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope (fun t => Real.log (part f (w t)))
    (fun t => response f (w t) (g-v) / part f (w t)) zero_lt_one hc
    (fun t ht => (hd.2 t ht.1).log (part_pos hf (line_field hv hh ht.1.le)).ne')
  refine ⟨w t,line_field hv hh ht.1.le,?_,?_,?_⟩
  · exact hb ▸ line_mono v hh ht.1.le
  · exact he ▸ line_mono v hh ht.2.le
  simpa only [he,hb,sub_zero,div_one] using heq.symm

lemma log_upper (hf : Repulsive f) (hv : Field v) (hg : Field g) (hle : v ≤ g) :
    Real.log (part f g) - Real.log (part f v) ≤ ∫ x, (g x - v x) := by
  have hh := difference hv hg hle
  obtain ⟨w,hw,_,_,he⟩ := log_mean hf hv hg hle
  rw [he,div_le_iff₀ (part_pos hf hw),← integral_mul_const]
  refine integral_mono (response_int hf hw hh) (hh.int.mul_const _) (fun x => ?_)
  exact mul_le_mul_of_nonneg_left
    (part_mono hf (blocked_field hf hw x) hw (blocked_le hf hw x)) (hh.nonneg _)

lemma loss_bound (hf : Repulsive f) (hv : Field v) {z : ℝ} (hz : ∀ x, v x ≤ z) (x : Space d) :
    (∫ y, (v y - blocked f v x y)) ≤ z * mass f := by
  have hh := blocked_field hf hv x
  rw [mass,← integral_sub_left_eq_self f volume x,← integral_const_mul]
  refine integral_mono (hv.int.sub hh.int) ((hf.integrable.comp_sub_left x).const_mul _)
    (fun y => ?_)
  change v y - blocked f v x y ≤ z * f (x-y)
  rw [blocked,show v y - v y * (1 - f (x-y)) = v y * f (x-y) by ring]
  exact mul_le_mul_of_nonneg_right (hz y) (hf.nonneg _)

/-- Blocking by a particle costs at most z times the integral of the interaction in log Z. -/
lemma blocked_lower (hf : Repulsive f) (hv : Field v) {z : ℝ} (hz : ∀ x, v x ≤ z)
    (x : Space d) :
    Real.exp (-z * mass f) * part f v ≤ part f (blocked f v x) := by
  have hh := blocked_field hf hv x
  have ha := part_pos hf hv
  have hb := part_pos hf hh
  rw [← le_div_iff₀ ha,← Real.le_log_iff_exp_le (div_pos hb ha),Real.log_div hb.ne' ha.ne']
  have h := (log_upper hf hh hv (blocked_le hf hv x)).trans (loss_bound hf hv hz x)
  linarith only [h]

lemma log_lower (hf : Repulsive f) (hv : Field v) (hg : Field g) (hle : v ≤ g)
    {z : ℝ} (hz : ∀ x, g x ≤ z) :
    Real.exp (-z * mass f) * (∫ x, (g x - v x)) ≤
      Real.log (part f g) - Real.log (part f v) := by
  have hh := difference hv hg hle
  obtain ⟨w,hw,_,hwg,he⟩ := log_mean hf hv hg hle
  rw [he,le_div_iff₀ (part_pos hf hw),mul_comm (Real.exp _),mul_assoc,← integral_mul_const]
  refine integral_mono (hh.int.mul_const _) (response_int hf hw hh) (fun x => ?_)
  exact mul_le_mul_of_nonneg_left (blocked_lower hf hw (fun y => (hwg y).trans (hz y)) x)
    (hh.nonneg _)

end Fields

end
end MayerRatios.Shore
