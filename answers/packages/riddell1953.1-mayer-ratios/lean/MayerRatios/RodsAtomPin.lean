module

public import MayerRatios.RodsAtomDensity
public import MayerRatios.ShoreScenePairs

@[expose] public section

namespace MayerRatios.Rods.Atomic

open Filter Finset MeasureTheory
open scoped Classical
noncomputable section

variable {τ : Measure ℝ} {n : ℕ}

def raw (τ : Measure ℝ) (M : Fin n → Measure Axis) :=
  ∫ X, boltzmann (thresholdGas τ) X ∂Measure.pi M

def slice (τ : Measure ℝ) (M : Fin n → Measure Axis) (x : Axis) :=
  raw τ fun i => tilt τ x (M i)

lemma kernel_integrable (ht : Thresholds 1 τ) (M : Fin n → Measure Axis)
    [∀ i, IsFiniteMeasure (M i)] :
    Integrable (boltzmann (thresholdGas τ)) (Measure.pi M) := by
  have hf := (Threshold.nearest_threshold ht).toRepulsive
  have hm : Measurable (boltzmann (ι := Fin n) (thresholdGas τ)) :=
    Finset.measurable_prod _ fun _ _ =>
      measurable_const.sub (hf.meas.comp ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun X => ?_)
  rw [Real.norm_of_nonneg (Canon.boltzmann_range hf X).1]
  exact (Canon.boltzmann_range hf X).2

lemma insert_eq (ht : Thresholds 1 τ) (i : Fin (n+1)) (x : Axis) (Y : Fin n → Axis) :
    boltzmann (thresholdGas τ) (i.insertNth (α := fun _ => Axis) x Y) =
      (∏ j, gap τ x (Y j)) * boltzmann (thresholdGas τ) Y := by
  have hf := (Threshold.nearest_threshold ht).toRepulsive
  let U : Option (Fin n) → Axis := fun j => j.elim x Y
  have he (j : Option (Fin n)) :
      (i.insertNth (α := fun _ => Axis) x Y) ((finSuccEquiv' i).symm j) = U j := by
    cases j <;> simp [U]
  rw [Canon.boltzmann_equiv (finSuccEquiv' i).symm _ _ he hf,Shore.Process.boltzmann_option hf]
  rfl

/-- Conditional on a labelled particle at x, the other measures acquire its pair factors. -/
lemma peel (ht : Thresholds 1 τ) (M : Fin (n+1) → Measure Axis)
    [∀ i, IsFiniteMeasure (M i)] (i : Fin (n+1)) :
    Integrable (slice τ (fun j => M (i.succAbove j))) (M i) ∧
      raw τ M = ∫ x, slice τ (fun j => M (i.succAbove j)) x ∂M i := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => Axis) i).symm
  let T := fun j => M (i.succAbove j)
  let Φ (p : Axis × (Fin n → Axis)) := boltzmann (thresholdGas τ) (e p)
  have hp : MeasurePreserving e ((M i).prod (Measure.pi T)) (Measure.pi M) :=
    (measurePreserving_piFinSuccAbove M i).symm
  have hi : Integrable Φ ((M i).prod (Measure.pi T)) :=
    hp.integrable_comp_of_integrable (kernel_integrable ht M)
  have he : slice τ T = fun x => ∫ Y, Φ (x,Y) ∂Measure.pi T := by
    funext x
    rw [slice,raw,tilt_integral ht]
    refine integral_congr_ae (.of_forall fun Y => ?_)
    exact (insert_eq ht i x Y).symm
  change Integrable (slice τ T) (M i) ∧ raw τ M = ∫ x, slice τ T x ∂M i
  rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [raw,← hp.integral_comp e.measurableEmbedding]
  exact integral_prod Φ hi

end
end MayerRatios.Rods.Atomic
