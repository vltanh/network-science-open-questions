module

public import MayerRatios.Initial
public import MayerRatios.Upward

@[expose] public section

namespace MayerRatios.Shape

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

open MayerRatios.Tree ShiftRoot
variable {d : ℕ} {f : Space d → ℝ} (i : Fin d)

def lit (i : Fin d) (f : Space d → ℝ) := {x : Space d | 0 < x i ∧ 0 < f x}

lemma lit_meas (hf : Repulsive f) : MeasurableSet (lit i f) :=
  (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    (measurableSet_lt measurable_const hf.meas)

lemma lit_pos (hf : Repulsive f) : 0 < volume (lit i f) := by
  by_contra! hn
  have hz : half i f =ᵐ[volume] 0 := by
    rw [EventuallyEq,ae_iff]
    refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp hn)
    intro x hx
    change half i f x ≠ 0 at hx
    by_cases hp : 0 < x i
    · rw [half,ite_eq_left hp] at hx
      exact ⟨hp,(hf.nonneg x).lt_of_ne hx.symm⟩
    exact (hx (ite_eq_right hp)).elim
  have h := integral_congr_ae hz
  simp only [half_mass hf,Pi.zero_apply,integral_zero] at h
  exact (half_pos (show 0 < mass f from hf.pos)).ne' h

lemma triangle_eq (hf : Repulsive f) (hu : rooted f 2 = 9/8) :
    (∫ z, triangleDensity f z ∂volume.prod volume) = 3 * mass f ^ 2 / 4 := by
  rw [rooted_two hf,star_pair_integral hf] at hu
  have h : 0 < mass f := hf.pos
  field_simp at hu
  linarith

lemma pair_eq (hf : Repulsive f) (hu : rooted f 2 = 9/8) :
    ∀ᵐ z : Space d × Space d ∂volume.prod volume,
    2 * triangleDensity f z =
      aligned i f z + aligned i f (z.1,z.1-z.2) + aligned i f (z.2,z.2-z.1) := by
  have ha := aligned_int i hf
  have hb := shear_preserves.integrable_comp_of_integrable ha
  have hc := (shear_preserves.comp Measure.measurePreserving_swap).integrable_comp_of_integrable ha
  have ht := (triangleDensity_int hf).const_mul (2:ℝ)
  let h := ((ha.add hb).add hc).sub ht
  suffices he :
      (∫ z, aligned i f z + aligned i f (z.1,z.1-z.2) + aligned i f (z.2,z.2-z.1) -
        2 * triangleDensity f z ∂volume.prod volume) = 0 by
    have hz := (integral_eq_zero_iff_of_nonneg
      (fun z => sub_nonneg.mpr (triangle_pair_bound i hf z)) h).mp he
    filter_upwards [hz] with z hz using (sub_eq_zero.mp hz).symm
  erw [integral_sub ((ha.add hb).add hc) ht, integral_const_mul,integral_add (ha.add hb) hc,
    integral_add ha hb,transport_integral ha shear_preserves,
    transport_integral ha (shear_preserves.comp Measure.measurePreserving_swap),aligned_integral i hf,
    triangle_eq hf hu]
  ring

lemma difference (hf : Repulsive f) (hu : rooted f 2 = 9/8) :
    ∀ᵐ z : Space d × Space d ∂volume.prod volume,
    z.1 ∈ lit i f → z.2 ∈ lit i f → f (z.1-z.2) = 1 := by
  filter_upwards [pair_eq i hf hu] with z h
  rintro ⟨hx,h₁⟩ ⟨hy,h₂⟩
  have q : f (z.2-z.1) = f (z.1-z.2) := by rw [← neg_sub,hf.even]
  have h₃ := hf.nonneg (z.1-z.2)
  have b : f z.1 * f z.2 * f (z.1-z.2) ≤ f z.1 * f (z.1-z.2) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h₁.le (hf.le_one _)) h₃
  have c : f z.1 * f z.2 * f (z.1-z.2) ≤ f z.2 * f (z.1-z.2) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h₂.le (hf.le_one _)) h₃
  have hc : f z.1 * f z.2 ≤ f z.1 * f z.2 * f (z.1-z.2) := by
    simp only [triangleDensity,aligned,Pi.sub_apply,q,ite_eq_left (mul_pos hx hy).le] at h
    rcases le_total (z.2 i) (z.1 i) with hxy | hxy
    · rw [ite_eq_left (mul_nonneg hx.le (sub_nonneg.mpr hxy))] at h
      split at h <;> linarith only [h,b,c,mul_nonneg h₂.le h₃]
    rw [ite_eq_left (mul_nonneg hy.le (sub_nonneg.mpr hxy))] at h
    split at h <;> linarith only [h,b,c,mul_nonneg h₁.le h₃]
  exact le_antisymm (hf.le_one _) (le_of_mul_le_mul_left ((mul_one _).le.trans hc) (mul_pos h₁ h₂))

end
end MayerRatios.Shape
