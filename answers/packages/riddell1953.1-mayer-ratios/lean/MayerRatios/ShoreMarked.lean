module

public import MayerRatios.ShoreMean
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace MayerRatios.Shore

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ} {A D : Set (Space d)}
    {w : Scene d → Space d → ℝ} {z t : ℝ}

open Averaging

def gate (f : Space d → ℝ) (A : Set (Space d)) (x y : Space d) :=
  if y ∈ A then 1 - f (x-y) else 1

def reweight (D : Set (Space d)) (b : Space d → ℝ) (z t : ℝ) (y : Space d) :=
  flat D (z-t) y + t * (mask D y * b y)

lemma gate_meas (hf : Repulsive f) (ha : MeasurableSet A) (x : Space d) :
    Measurable (gate f A x) :=
  Measurable.ite ha (measurable_const.sub
    (hf.meas.comp (measurable_const.sub measurable_id))) measurable_const

lemma gate_limits (hf : Repulsive f) (A : Set (Space d)) (x y : Space d) :
    0 ≤ gate f A x y ∧ gate f A x y ≤ 1 := by
  unfold gate
  split_ifs
  · exact ⟨sub_nonneg.mpr (hf.le_one _),sub_le_self _ (hf.nonneg _)⟩
  exact ⟨zero_le_one,le_rfl⟩

lemma tilted_field (hf : Repulsive f) (hd : Region D) (ha : MeasurableSet A)
    (ht : t ∈ Set.Icc 0 z) (x : Space d) : Field (reweight D (gate f A x) z t) :=
  (hd.flat (sub_nonneg.mpr ht.2)).plus
    ((hd.unit.mult (gate_meas hf ha x) (gate_limits hf A x)).times ht.1)

lemma tilted_le (hf : Repulsive f) (D A : Set (Space d)) (ht : 0 ≤ t) (x : Space d) :
    reweight D (gate f A x) z t ≤ flat D z := by
  intro y
  have h := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (maskLimits D y).1 (gate_limits hf A x y).2) ht
  unfold reweight flat
  linarith

lemma reweight_id (hf : Repulsive f) (hd : Region D) (ha : MeasurableSet A)
    (ht : t ∈ Set.Icc 0 z) (x : Space d) :
    (∫ Y, seen f A Y x * futureZ f D (avail f) z t Y ∂ensemble f (mask D) t) =
      part f (reweight D (gate f A x) z t) := by
  have h := superpose hf (hd.flat (sub_nonneg.mpr ht.2)) hd.unit (gate_meas hf ha x)
    (gate_limits hf A x) ht.1
  have hl (Y : Scene d) : damp f Y (flat D (z-t)) = rest D (avail f) z t Y := by
    funext y
    simp [flat,damp,rest,localWeight,mul_assoc]
  simp only [hl] at h
  exact h

lemma univ_id (hf : Repulsive f) (hd : Region D) (ht : t ∈ Set.Icc 0 z) (x : Space d) :
    (∫ Y, avail f Y x * futureZ f D (avail f) z t Y ∂ensemble f (mask D) t) =
      part f (reweight D (gate f Set.univ x) z t) := by
  simpa only [seen,Set.mem_univ,ite_true,avail] using!
    reweight_id hf hd MeasurableSet.univ ht x

lemma diff_eq (f : Space d → ℝ) (D A : Set (Space d)) (z t : ℝ) (x y : Space d) :
    reweight D (gate f A x) z t y - reweight D (gate f Set.univ x) z t y =
      t * (mask (D \ A) y * f (x-y)) := by
  by_cases ha : y ∈ A <;> by_cases hd : y ∈ D <;>
    simp [reweight,gate,ha,hd]
  ring

lemma full_eq (f : Space d → ℝ) (D : Set (Space d)) (z t : ℝ) (x y : Space d) :
    flat D z y - reweight D (gate f Set.univ x) z t y = t * (mask D y * f (x-y)) := by
  simp [flat,reweight,gate]
  ring

lemma full_lower (hf : Repulsive f) (hd : Region D) (ht : t ∈ Set.Icc 0 z) (x : Space d) :
    Real.exp (-t * mass f) * Z f D z ≤ part f (reweight D (gate f Set.univ x) z t) := by
  have hp := ht.1.trans ht.2
  have h := exp_bound hf (tilted_field hf hd MeasurableSet.univ ht x) (hd.flat hp)
    (tilted_le hf D Set.univ ht.1 x) (flat_le D hp)
  simp only [full_eq,integral_const_mul,maskIntegral hd.meas] at h
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Z_pos hf hd hp).le
  rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (potential_range hf D x).2 ht.1)

lemma tilted_gap (hf : Repulsive f) (hd : Region D) (ha : MeasurableSet A)
    (ht : t ∈ Set.Icc 0 z) (x : Space d) :
    (Real.exp (-z*mass f) * (t*potential f (D \ A) x)) *
      (Real.exp (-t*mass f) * Z f D z) ≤
    part f (reweight D (gate f A x) z t) - part f (reweight D (gate f Set.univ x) z t) := by
  let g := reweight D (gate f A x) z t
  let v := reweight D (gate f Set.univ x) z t
  have hv := tilted_field hf hd MeasurableSet.univ ht x
  have hg := tilted_field hf hd ha ht x
  have hle : v ≤ g := by
    intro y
    apply sub_nonneg.mp
    rw [show g y - v y = _ from diff_eq f D A z t x y]
    exact mul_nonneg ht.1 (mul_nonneg (maskLimits _ _).1 (hf.nonneg _))
  have hz := ht.1.trans ht.2
  have hc := (partCompare hf hv hg hle
    (fun y => (tilted_le hf D A ht.1 x y).trans (flat_le D hz y))).1
  simp only [diff_eq,integral_const_mul,maskIntegral (hd.meas.diff ha)] at hc
  have hp := Fields.part_pos hf hv
  have hq := Fields.part_pos hf hg
  rw [← Real.log_div hq.ne' hp.ne'] at hc
  have hu := hc.trans (Real.log_le_sub_one_of_pos (div_pos hq hp))
  refine le_trans (mul_le_mul_of_nonneg_left (full_lower hf hd ht x)
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg ht.1 (potential_range hf (D \ A) x).1))) ?_
  have he := mul_le_mul_of_nonneg_right hu hp.le
  rw [sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at he
  exact he

lemma charge_gap (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (ht : t ≤ z) (Y : Scene d) (x : Space d) :
    Real.exp (-(z-t)*mass f) * (w Y x * futureZ f D (avail f) z t Y -
      avail f Y x * futureZ f D (avail f) z t Y) ≤
      charge f D A w z t Y x - charge f D D (avail f) z t Y x := by
  have hh := traceFull hf D
  let b := futureZ f D (avail f) z t Y
  have hb : 0 ≤ b := (hh.pos hf hd ht Y).le
  have he := mul_le_mul_of_nonneg_left (entropy (hw.ratio_pos hf ha ht Y x)
    (hh.ratio_pos hf hd ht Y x)) (mul_nonneg hb (availLimits hf Y x).1)
  have hk := mul_le_mul_of_nonneg_right (hw.ratio hf ha ht Y x).1
    (mul_nonneg (sub_nonneg.mpr (hw.bounds Y x).1) hb)
  unfold charge
  linarith only [he,hk]

lemma partial_int (hw : Trace f D A w) (hf : Repulsive f) (hd : Region D)
    (ht : t ∈ Set.Icc 0 z) (x : Space d) :
    Integrable (fun Y => w Y x * futureZ f D (avail f) z t Y) (ensemble f (mask D) t) := by
  have hm := hw.meas.comp (measurable_id.prodMk (measurable_const (a:=x)))
  simp only [Function.comp_def,Function.uncurry,id_eq] at hm
  refine (future_int hf hd ht).bdd_mul hm.aestronglyMeasurable (c:=1) (.of_forall fun Y => ?_)
  rw [Real.norm_of_nonneg (hw.unit hf Y x).1]
  exact (hw.unit hf Y x).2

lemma flow_gap (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (ht : t ∈ Set.Icc 0 z) (x : Space d) :
    t * Real.exp (-2*z*mass f) * potential f (D \ A) x * Z f D z ≤
    flow f D A (seen f A) z t x - flow f D D (avail f) z t x := by
  have hw := traceSeen hf D ha.meas
  have hh := traceFull hf D
  have hi := partial_int hw hf hd ht x
  have hj := partial_int hh hf hd ht x
  rw [flow_eq f D A _ ht,flow_eq f D D _ ht,
    ← integral_sub (hw.charge_int hf hd ha ht x) (hh.charge_int hf hd hd ht x)]
  have h := integral_mono ((hi.sub hj).const_mul (Real.exp (-(z-t)*mass f)))
    ((hw.charge_int hf hd ha ht x).sub (hh.charge_int hf hd hd ht x))
    (fun Y => charge_gap hw hf hd ha ht.2 Y x)
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul,integral_sub hi hj,reweight_id hf hd ha.meas ht x,
    univ_id hf hd ht x] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (tilted_gap hf hd ha.meas ht x)
    (Real.exp_pos _).le).trans h)
  rw [show -2*z*mass f = -(z-t)*mass f + -z*mass f + -t*mass f by ring,
    Real.exp_add,Real.exp_add]
  exact le_of_eq (by ring)

lemma allocated_gap (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (hz : 0 ≤ z) (x : Space d) :
    z^2 / 2 * Real.exp (-2*z*mass f) * potential f (D \ A) x ≤
      allocated f D A (seen f A) z x - allocated f D D (avail f) z x := by
  have hw := traceSeen hf D ha.meas
  have hh := traceFull hf D
  have hi := hw.flow_int hf hd ha hz x
  have hj := hh.flow_int hf hd hd hz x
  have hid : IntegrableOn (fun t : ℝ => t) (Set.Ioc 0 z) :=
    continuous_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have he : (∫ t in Set.Ioc 0 z, t) = z^2/2 := by
    rw [← intervalIntegral.integral_of_le hz,integral_id]
    ring
  unfold allocated
  rw [← sub_div, le_div_iff₀ (Z_pos hf hd hz),← integral_sub hi hj,
    ← he,← integral_mul_const,← integral_mul_const,← integral_mul_const]
  exact setIntegral_mono_on (((hid.mul_const _).mul_const _).mul_const _)
    (hi.sub hj) measurableSet_Ioc fun _ ht => flow_gap hf hd ha (Set.Ioc_subset_Icc_self ht) x

lemma lower_allocation (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (hs : A ⊆ D) (hz : 0 < z) :
    z^2 / 2 * Real.exp (-2*z*mass f) * crossing f A (D \ A) ≤
      Real.log (Z f A z) - ∫ x in A, allocated f D D (avail f) z x := by
  have hw := traceSeen hf D ha.meas
  have hh := traceFull hf D
  have hi := hw.allocated_int hf hd ha hz.le ha
  have hj := hh.allocated_int hf hd hd hz.le ha
  rw [← hw.account hf hd ha hs hz,← integral_sub hi hj,crossing,← integral_const_mul]
  exact integral_mono ((potential_int hf (D \ A) ha.fin).const_mul _) (hi.sub hj)
    (allocated_gap hf hd ha hz.le)

lemma upper_allocation (hf : Repulsive f) (hd : Region D) (ha : Region A)
    (hs : A ⊆ D) (hz : 0 < z) :
    Real.log (Z f A z) - (∫ x in A, allocated f D D (avail f) z x) ≤
      z^2 * crossing f A (D \ A) := by
  have h := join_bound hf ha hd hs hz.le
  have he := hd.diff ha.meas
  have hk := lower_allocation hf hd he Set.sdiff_subset hz
  have hj : 0 ≤ crossing f (D \ A) (D \ (D \ A)) :=
    integral_nonneg fun x => integral_nonneg fun y => hf.nonneg _
  have hh := traceFull hf D
  have hi := hh.allocated_int hf hd hd hz.le hd
  have ht := hh.account hf hd hd (Set.Subset.rfl) hz
  rw [setIntegral_sdiff ha.meas hi hs,ht] at hk
  have hn : 0 ≤ z^2 / 2 * Real.exp (-2*z*mass f) := by positivity
  linarith only [h, (mul_nonneg hn hj).trans hk]

end
end MayerRatios.Shore
