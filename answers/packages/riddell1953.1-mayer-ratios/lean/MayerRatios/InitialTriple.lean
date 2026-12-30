module

public import MayerRatios.Leaves
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

namespace MayerRatios.Tree

open MeasureTheory Filter
open scoped Classical
noncomputable section

variable {d : ℕ} {f : Space d → ℝ}

private abbrev PairVol (d : ℕ) : Measure (Space d × Space d) :=
  volume.prod volume

private def aligned (i : Fin d) (f : Space d → ℝ) (z : Space d × Space d) : ℝ :=
  if 0 ≤ z.1 i * z.2 i then f z.1 * f z.2 else 0

private lemma aligned_int (i : Fin d) (hf : Repulsive f) :
    Integrable (aligned i f) (PairVol d) := by
  exact (hf.integrable.mul_prod hf.integrable).indicator (s := {z | 0 ≤ z.1 i * z.2 i})
    (measurableSet_le measurable_const (((measurable_pi_apply i).comp measurable_fst).mul
      ((measurable_pi_apply i).comp measurable_snd)))

private lemma reflect_preserves :
    MeasurePreserving (fun z : Space d × Space d => (z.1,-z.2)) (PairVol d) (PairVol d) :=
  (MeasurePreserving.id _).prod (Measure.measurePreserving_neg _)

private lemma shear_preserves :
    MeasurePreserving (fun z : Space d × Space d => (z.1,z.1-z.2)) (PairVol d) (PairVol d) := by
  simpa only [Function.comp_def, neg_sub] using
    (reflect_preserves (d := d)).comp (measurePreserving_prod_sub volume volume)

private lemma transport_integral {g : Space d × Space d → ℝ}
    {p : Space d × Space d → Space d × Space d} (hg : Integrable g (PairVol d))
    (hp : MeasurePreserving p (PairVol d) (PairVol d)) :
    ∫ z, g (p z) ∂PairVol d = ∫ z, g z ∂PairVol d := by
  rw [← integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hg.aestronglyMeasurable),
    hp.map_eq]

private lemma aligned_integral (i : Fin d) (hf : Repulsive f) :
    (∫ z, aligned i f z ∂PairVol d) = mass f ^ 2 / 2 := by
  have ha := aligned_int i hf
  have hb := reflect_preserves.integrable_comp_of_integrable ha
  have hn : ∀ᵐ x : Space d, x i ≠ 0 :=
    compl_mem_ae_iff.2 (Measure.pi_hyperplane (α := fun _ : Fin d => ℝ) (fun _ => volume) i (0:ℝ))
  have hs : (∫ z, aligned i f z + aligned i f (z.1,-z.2) ∂PairVol d) = mass f ^ 2 := by
    rw [pow_two,mass,← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hn,
      Measure.quasiMeasurePreserving_snd.ae hn] with z hx hy
    simp only [aligned,Pi.neg_apply,hf.even,mul_neg]
    rcases (mul_ne_zero hx hy).lt_or_gt with h | h
    · rw [ite_eq_right (not_le.mpr h),ite_eq_left (neg_nonneg.mpr h.le),zero_add]
    · rw [ite_eq_left h.le,ite_eq_right (not_le.mpr (neg_lt_zero.mpr h)),add_zero]
  erw [integral_add ha hb, transport_integral ha reflect_preserves] at hs
  linarith

/-- The product of the three repulsive weights on a triangle. -/
def triangleDensity (f : Space d → ℝ) (z : Space d × Space d) : ℝ :=
  f z.1 * f z.2 * f (z.1 - z.2)

lemma triangleDensity_int (hf : Repulsive f) :
    Integrable (triangleDensity f) (volume.prod volume) := by
  have hm : Measurable (triangleDensity f) :=
    ((hf.meas.comp measurable_fst).mul (hf.meas.comp measurable_snd)).mul
      (hf.meas.comp (measurable_fst.sub measurable_snd))
  refine (hf.integrable.mul_prod hf.integrable).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  unfold triangleDensity
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hf.nonneg _) (hf.nonneg _)) (hf.nonneg _))]
  exact mul_le_of_le_one_right (mul_nonneg (hf.nonneg _) (hf.nonneg _)) (hf.le_one _)

private lemma triangle_pair_bound (i : Fin d) (hf : Repulsive f) (z : Space d × Space d) :
    2 * triangleDensity f z ≤
      aligned i f z + aligned i f (z.1,z.1-z.2) + aligned i f (z.2,z.2-z.1) := by
  obtain ⟨x,y⟩ := z
  have q : f (y-x) = f (x-y) := by rw [← neg_sub, hf.even]
  have a : f x * f y * f (x-y) ≤ f x * f y :=
    mul_le_of_le_one_right (mul_nonneg (hf.nonneg _) (hf.nonneg _)) (hf.le_one _)
  have b : f x * f y * f (x-y) ≤ f x * f (x-y) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hf.nonneg _) (hf.le_one _)) (hf.nonneg _)
  have c : f x * f y * f (x-y) ≤ f y * f (x-y) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hf.nonneg _) (hf.le_one _)) (hf.nonneg _)
  have n := mul_nonneg (mul_nonneg (hf.nonneg x) (hf.nonneg y)) (hf.nonneg (x-y))
  simp only [triangleDensity,aligned,Pi.sub_apply,q]
  by_cases h : 0 ≤ x i * y i
  · rw [ite_eq_left h]
    by_cases h' : 0 ≤ x i * (x i-y i)
    · rw [ite_eq_left h']
      split <;> linarith
    · have p : 0 ≤ y i * (y i-x i) := by nlinarith [sq_nonneg (x i-y i)]
      rw [ite_eq_right h',ite_eq_left p]
      linarith
  · have p : 0 ≤ x i * (x i-y i) := by nlinarith [sq_nonneg (x i)]
    have r : 0 ≤ y i * (y i-x i) := by nlinarith [sq_nonneg (y i)]
    rw [ite_eq_right h,ite_eq_left p,ite_eq_left r]
    linarith

/-- Rooting a triangle at its different vertices counts at least two pairs of
aligned displacements in any chosen coordinate. Each pair costs half the product mass. -/
lemma triangle_integral_le (i : Fin d) (hf : Repulsive f) :
    (∫ z, triangleDensity f z ∂volume.prod volume) ≤ 3 * mass f ^ 2 / 4 := by
  have ha := aligned_int i hf
  have hb := shear_preserves.integrable_comp_of_integrable ha
  have hc := (shear_preserves.comp Measure.measurePreserving_swap).integrable_comp_of_integrable ha
  have h := integral_mono ((triangleDensity_int hf).const_mul 2) ((ha.add hb).add hc)
    (triangle_pair_bound i hf)
  simp only [Pi.add_apply, Function.comp_apply,Prod.fst_swap,Prod.snd_swap] at h
  erw [integral_const_mul,integral_add (ha.add hb) hc,integral_add ha hb,
    transport_integral ha shear_preserves,
    transport_integral ha (shear_preserves.comp Measure.measurePreserving_swap),
    aligned_integral i hf] at h
  linarith

end
end MayerRatios.Tree
