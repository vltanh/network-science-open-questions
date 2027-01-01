module

public import CliqueSubdivisions.ExpClockSplit

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

attribute [local instance] unitProbability

lemma exp_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂expMeasure 1) =
      ∫ x, (if 0 ≤ x then Real.exp (-x) else 0) * f x := by
  have hq : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal _).ennreal_ofReal
  have hfin : ∀ᵐ x ∂volume, exponentialPDF 1 x < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  change (∫ x, f x ∂volume.withDensity (exponentialPDF 1)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hq hfin]
  apply integral_congr_ae
  refine Eventually.of_forall ?_
  intro x
  dsimp only
  rw [exponentialPDF_eq,ENNReal.toReal_ofReal]
  · simp
  split <;> positivity

lemma exp_positive : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  have h := cdf_expMeasure_eq (show (0:ℝ) < 1 from zero_lt_one) 0
  rw [cdf_eq_real] at h
  simp at h
  rw [ae_iff]
  rw [measureReal_eq_zero_iff] at h
  simp only [not_lt]
  exact h

lemma memoryless (f : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, if a < x then f (x-a) else 0 ∂expMeasure 1) =
      Real.exp (-a) * ∫ x, f x ∂expMeasure 1 := by
  rw [exp_integral,exp_integral,←integral_const_mul,← integral_add_right_eq_self _ a]
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    simp [ae_iff]
  apply integral_congr_ae
  filter_upwards [hne] with x hx
  rcases hx.lt_or_gt with h|h
  · rw [ite_eq_right (show ¬a < x+a by linarith),ite_eq_right (not_le.mpr h)]
    ring
  · rw [ite_eq_left (show a < x+a by linarith),ite_eq_left (show 0 ≤ x+a by linarith),
      ite_eq_left h.le,add_sub_cancel_right,neg_add,Real.exp_add]
    ring

lemma integrate_atom (b : ℕ) {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    (∫ x, if x ≤ a then poissonAtom (a-x) b * c else 0 ∂expMeasure 1) =
      poissonAtom a (b+1) * c := by
  rw [exp_integral]
  let f (x : ℝ) := (Real.exp (-a) / b.factorial * c) * (a-x)^b
  calc
    _ = ∫ x, (Set.Icc 0 a).indicator f x := by
      apply integral_congr_ae
      refine Eventually.of_forall ?_
      intro x
      dsimp only
      by_cases hx : 0 ≤ x
      · by_cases hxa : x ≤ a
        · rw [Set.indicator_of_mem (show x ∈ Set.Icc 0 a from ⟨hx,hxa⟩),ite_eq_left hx,ite_eq_left hxa]
          unfold poissonAtom f
          rw [show Real.exp (-a) = Real.exp (-x) * Real.exp (-(a-x)) by
            rw [←Real.exp_add];ring_nf]
          ring
        · simp [hx,hxa]
      · simp [hx]
    _ = _ := by
      unfold f
      rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
        integral_const_mul,←intervalIntegral.integral_of_le ha,
        intervalIntegral.integral_comp_sub_left (fun x => x^b) a,
        sub_self,sub_zero,integral_pow]
      rw [poissonAtom,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,zero_pow (by omega)]
      field_simp
      ring

lemma split_probability (d : ℕ) {S : Set Ω} (hS : MeasurableSet S) :
    law.real S = ∫ x, law.real {ω | push d x ω ∈ S} ∂expMeasure 1 := by
  have h := hS.preimage (push_measurable d)
  rw [←(push_preserving d).measureReal_preimage hS.nullMeasurableSet,
    ←integral_indicator_one h,integral_prod _ (Integrable.indicator (f := (1 : ℝ × Ω → ℝ)) (integrable_const (1:ℝ)) h)]
  apply integral_congr_ae
  refine Eventually.of_forall ?_
  intro x
  have hx : Measurable (push d x) :=
    (push_measurable d).comp (measurable_const.prodMk measurable_id)
  exact integral_indicator_one (hS.preimage hx)

end CliqueSubdivisions.Arrival.Exponential
