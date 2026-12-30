module

public import MayerRatios.ShoreDefs
public import MayerRatios.CanonIntegral
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

namespace MayerRatios.Shore.Fields

open Filter Topology Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ} {f v g : Space d → ℝ}

lemma boltzmann_meas (hf : Repulsive f) (n : ℕ) : Measurable (boltzmann (ι := Fin n) f) :=
  Finset.measurable_prod _ fun _ _ =>
    measurable_const.sub (hf.meas.comp ((measurable_pi_apply _).sub (measurable_pi_apply _)))

lemma weighted_meas (hf : Repulsive f) (hv : Measurable v) (n : ℕ) :
    Measurable (weighted (n := n) f v) :=
  (Finset.measurable_prod _ fun i _ => hv.comp (measurable_pi_apply i)).mul (boltzmann_meas hf _)

lemma weighted_nonneg (hf : Repulsive f) (hv : Field v) {n : ℕ} (Y : Fin n → Space d) :
    0 ≤ weighted f v Y :=
  mul_nonneg (prod_nonneg fun _ _ => hv.nonneg _) (Canon.boltzmann_range hf Y).1

lemma weighted_mono (hf : Repulsive f) (hv : Field v) (hle : v ≤ g) {n : ℕ}
    (Y : Fin n → Space d) : weighted f v Y ≤ weighted f g Y :=
  mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => hv.nonneg _) fun _ _ => hle _)
    (Canon.boltzmann_range hf Y).1

lemma ideal_int (hv : Field v) (n : ℕ) :
    Integrable (fun Y : Fin n → Space d => ∏ i, v (Y i)) volume :=
  Integrable.fintype_prod (μ := fun _ : Fin n => volume) (f := fun _ => v) fun _ => hv.int

lemma ideal_mass (v : Space d → ℝ) (n : ℕ) :
    (∫ Y : Fin n → Space d, ∏ i, v (Y i)) = (∫ x, v x)^n := by
  erw [integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure (Space d)))
    (fun _ => v)]
  simp

lemma weighted_int (hf : Repulsive f) (hv : Field v) (n : ℕ) :
    Integrable (weighted (n := n) f v) volume := by
  apply (ideal_int hv n).mul_bdd (c := 1) (boltzmann_meas hf n).aestronglyMeasurable
  refine Eventually.of_forall fun Y => ?_
  rw [Real.norm_of_nonneg (Canon.boltzmann_range hf Y).1]
  exact (Canon.boltzmann_range hf Y).2

/-- The contribution of configurations with n labels to the partition function. -/
def coeff (f v : Space d → ℝ) (n : ℕ) :=
  (∫ Y : Fin n → Space d, weighted f v Y) / n.factorial

lemma coeff_meas (hf : Repulsive f) {X : Type} [MeasurableSpace X]
    {g : X → Space d → ℝ} (hg : Measurable (Function.uncurry g)) (n : ℕ) :
    Measurable (fun x => coeff f (g x) n) := by
  have hm : Measurable (fun p : X × (Fin n → Space d) => weighted f (g p.1) p.2) :=
    (Finset.measurable_prod _ fun i _ => hg.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))).mul
        ((boltzmann_meas hf n).comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.div_const _

lemma coeff_zero (f v : Space d → ℝ) : coeff f v 0 = 1 := by
  simp only [coeff,weighted,Canon.vacuum,mul_one,ideal_mass,pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one]

lemma coeff_range (hf : Repulsive f) (hv : Field v) (n : ℕ) :
    0 ≤ coeff f v n ∧ coeff f v n ≤ (∫ x, v x)^n / n.factorial := by
  refine ⟨div_nonneg (integral_nonneg (weighted_nonneg hf hv)) (by positivity),?_⟩
  rw [← ideal_mass]
  refine div_le_div_of_nonneg_right (integral_mono (weighted_int hf hv n)
    (ideal_int hv n) (fun Y => ?_)) (by positivity)
  exact mul_le_of_le_one_right (prod_nonneg fun _ _ => hv.nonneg _)
    (Canon.boltzmann_range hf Y).2

lemma coeff_mono (hf : Repulsive f) (hv : Field v) (hg : Field g) (hle : v ≤ g) (n : ℕ) :
    coeff f v n ≤ coeff f g n :=
  div_le_div_of_nonneg_right (integral_mono (weighted_int hf hv n) (weighted_int hf hg n)
    (weighted_mono hf hv hle)) (by positivity)

lemma coeff_sum (hf : Repulsive f) (hv : Field v) : HasSum (coeff f v) (part f v) :=
  (Summable.of_nonneg_of_le (fun n => (coeff_range hf hv n).1) (fun n => (coeff_range hf hv n).2)
    (Real.summable_pow_div_factorial _)).hasSum

lemma part_mono (hf : Repulsive f) (hv : Field v) (hg : Field g) (hle : v ≤ g) :
    part f v ≤ part f g :=
  hasSum_le (coeff_mono hf hv hg hle) (coeff_sum hf hv) (coeff_sum hf hg)

end
end MayerRatios.Shore.Fields
