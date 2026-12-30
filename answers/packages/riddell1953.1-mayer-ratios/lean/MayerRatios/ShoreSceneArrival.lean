module

public import MayerRatios.ShoreSceneSeries

@[expose] public section

namespace MayerRatios.Shore.Process

open Filter Topology Finset MeasureTheory Metric
open scoped Classical
noncomputable section

variable {d : ℕ} {f h : Space d → ℝ}

variable {U : Scene d → ℝ} {M : ℝ}

def arrival (f h : Space d → ℝ) (U : Scene d → ℝ) (Y : Scene d) :=
  ∫ x, h x * avail f Y x * U (addPoint x Y)

lemma arrival_measurable (hf : Repulsive f) (hh : Field h) (hu : Measurable U) :
    Measurable (arrival f h U) := by
  apply measurable_sections
  intro n
  have hc : Measurable (fun p : (Fin n → Space d) × Space d =>
      (Fin.cons p.2 p.1 : Fin (n+1) → Space d)) := by
    apply Measurable.of_eval
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using (measurable_snd :
        Measurable (fun p : (Fin n → Space d) × Space d => p.2))
    | succ i => simpa only [Fin.cons_succ] using!
        ((measurable_pi_apply i).comp (measurable_fst :
          Measurable (fun p : (Fin n → Space d) × Space d => p.1)))
  have ha : Measurable (fun p : (Fin n → Space d) × Space d => avail f ⟨n,p.1⟩ p.2) := by
    change Measurable (fun p : (Fin n → Space d) × Space d => ∏ i, (1 - f (p.2 - p.1 i)))
    refine Finset.measurable_prod _ fun i _ => ?_
    exact measurable_const.sub
      (hf.meas.comp (measurable_snd.sub ((measurable_pi_apply i).comp measurable_fst)))
  have hm : Measurable (fun p : (Fin n → Space d) × Space d =>
      h p.2 * avail f ⟨n,p.1⟩ p.2 * U (addPoint p.2 ⟨n,p.1⟩)) :=
    ((hh.meas.comp measurable_snd).mul ha).mul (hu.comp ((measurable_mk d (n+1)).comp hc))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

lemma arrival_bound (hf : Repulsive f) (hh : Field h) (hb : ∀ Y, |U Y| ≤ M)
    (Y : Scene d) : |arrival f h U Y| ≤ (∫ x, h x)*M := by
  rw [arrival, ← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hh.int.mul_const M) ?_
  filter_upwards with x
  have ha : 0 ≤ avail f Y x := prod_nonneg fun _ _ => sub_nonneg.mpr (hf.le_one _)
  have ha' : avail f Y x ≤ 1 := prod_le_one₀ (fun _ _ => sub_nonneg.mpr (hf.le_one _))
    (fun _ _ => sub_le_self _ (hf.nonneg _))
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (hh.nonneg x) ha), Real.norm_eq_abs]
  exact mul_le_mul (mul_le_of_le_one_right (hh.nonneg _) ha') (hb _) (abs_nonneg _) (hh.nonneg _)

lemma weighted_cons (hf : Repulsive f) (h : Space d → ℝ) (x : Space d)
    {n : ℕ} (Y : Fin n → Space d) :
    weighted f h (Fin.cons x Y : Fin (n+1) → Space d) =
      weighted f h Y * (h x * avail f ⟨n,Y⟩ x) := by
  rw [weighted, Fin.prod_univ_succ, boltzmann_cons hf, weighted]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

/-- Separate the first label, leaving the original ordering on all other labels. -/
lemma slice_arrival (hf : Repulsive f) (hh : Field h)
    (hu : Measurable U) (hb : ∀ Y, |U Y| ≤ M) (n : ℕ) :
    slice f h (n+1) U = slice f h n (arrival f h U) := by
  let S := fun Y : Fin (n+1) → Space d => weighted f h Y * U ⟨n+1,Y⟩
  let J := fun p : Space d × (Fin n → Space d) =>
    (Fin.cons p.1 p.2 : Fin (n+1) → Space d)
  have hj : MeasurePreserving J volume volume := by
    have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Space d) 0).symm
    convert hp using 1
    funext p
    simp only [J, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq]
  have hi : Integrable (S ∘ J) volume :=
    hj.integrable_comp_of_integrable (slice_int hf hh hu hb _)
  have he : (∫ Y, S Y) = ∫ p, (S ∘ J) p := by
    rw [← (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Space d) 0).symm.integral_comp']
    apply integral_congr_ae
    filter_upwards with p
    simp only [J, Function.comp_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq]
  change (∫ Y, S Y) = _
  erw [he, integral_prod_symm _ hi, slice]
  apply integral_congr_ae
  filter_upwards with Y
  rw [arrival, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Function.comp_apply, S, J, weighted_cons hf, addPoint, mul_assoc]

end
end MayerRatios.Shore.Process
