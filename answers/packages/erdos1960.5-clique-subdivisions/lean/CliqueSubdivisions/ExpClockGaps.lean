module

public import CliqueSubdivisions.ExpClockDefs

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

attribute [local instance] unitProbability

lemma intensity_measurable (d : ℕ) : Measurable (intensity d) := by
  unfold intensity
  fun_prop

theorem gap_law (d i : ℕ) : MeasurePreserving (gap d i) law (expMeasure 1) := by
  exact measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ => expMeasure 1) (d,i)

theorem gap_independent : iIndepFun (fun p : ℕ × ℕ => gap p.1 p.2) law := by
  exact iIndepFun_infinitePi (P := fun _ : ℕ × ℕ => expMeasure 1)
    (X := fun _ x => x) (fun _ => measurable_id)

theorem gamma_measurable (d b : ℕ) : Measurable (Γ d b) := by
  exact Finset.measurable_fun_sum _ (fun i _ => (gap_law d i).measurable)

theorem count_measurable (d : ℕ) : Measurable (fun p : ℝ × Ω => count d p.1 p.2) := by
  let P (p : ℝ × Ω) (k : ℕ) := intensity d p.1 < Γ d (k+1) p.2
  let S := {p | ∃ k : ℕ, P p k}
  have hP (k : ℕ) : MeasurableSet {p | P p k} :=
    measurableSet_lt ((intensity_measurable d).comp measurable_fst)
      ((gamma_measurable d (k+1)).comp measurable_snd)
  have hS : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion hP
  have hF := measurable_find (p := fun p : S => P p.val) (fun p => p.property)
    (fun k => (hP k).preimage measurable_subtypeVal)
  exact hF.dite (g := fun _ => 0) measurable_const hS

end CliqueSubdivisions.Arrival.Exponential
