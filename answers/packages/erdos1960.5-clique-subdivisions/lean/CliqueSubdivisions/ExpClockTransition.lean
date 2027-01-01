module

public import CliqueSubdivisions.ExpClockRenewal

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

attribute [local instance] unitProbability

def transition (d : ℕ) (a : ℝ) (b : ℕ) (S : Set Ω) :=
  block d a b ∩ advance d a b ⁻¹' S

lemma transition_measurable (d : ℕ) (a : ℝ) (b : ℕ) {S : Set Ω} (hS : MeasurableSet S) :
    MeasurableSet (transition d a b S) :=
  (block_measurable d a b).inter (hS.preimage (advance_measurable d a b))

lemma transition_zero (d : ℕ) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) (S : Set Ω) :
    law.real {ω | push d x ω ∈ transition d a 0 S} =
      if a < x then law.real {ω | push d (x-a) ω ∈ S} else 0 := by
  by_cases hx : a < x <;>
    simp [transition,block,advance_zero,gamma_push,gamma_zero,ha,hx]

lemma transition_succ (d b : ℕ) (a x : ℝ) (S : Set Ω) :
    law.real {ω | push d x ω ∈ transition d a (b+1) S} =
      if x ≤ a then law.real (transition d (a-x) b S) else 0 := by
  by_cases hx : x ≤ a
  · rw [ite_eq_left hx]
    apply congrArg law.real
    ext ω
    simp [transition,block,advance_succ,gamma_push,le_sub_iff_add_le,sub_lt_iff_lt_add]
  rw [ite_eq_right hx,←measureReal_empty (μ := law)]
  apply measureReal_congr
  filter_upwards [strict_ae] with ω hh
  have hv : 0 ≤ Γ d b ω :=
    (gamma_zero d ω).symm.le.trans ((hh d).monotone (Nat.zero_le b))
  have hn : ¬ Γ d b ω + x ≤ a := by linarith only [hx,hv]
  simp [transition,block,gamma_push,hn]

/-- The joint mass of b arrivals by time a and an event of the residual streams. -/
lemma transition_prob (d b : ℕ) {a : ℝ} (ha : 0 ≤ a) {S : Set Ω} (hS : MeasurableSet S) :
    law.real (transition d a b S) = poissonAtom a b * law.real S := by
  induction b generalizing a with
  | zero =>
    rw [split_probability d (transition_measurable _ _ _ hS)]
    simp_rw [transition_zero d ha]
    rw [memoryless (fun x => law.real {ω | push d x ω ∈ S}) ha,←split_probability d hS]
    simp [poissonAtom]
  | succ b ih =>
    rw [split_probability d (transition_measurable _ _ _ hS),
      ←integrate_atom b ha (law.real S)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [transition_succ]
    split
    next hx => exact ih (sub_nonneg.mpr hx)
    · rfl

lemma block_prob (d b : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    law.real (block d a b) = poissonAtom a b := by
  simpa [transition] using (transition_prob d b ha MeasurableSet.univ)

end CliqueSubdivisions.Arrival.Exponential
