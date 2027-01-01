module

public import CliqueSubdivisions.ExpClockProduct

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

open Histogram

lemma family_lower {ι : Type} (A : ι → Set Ω) (S : Set Ω) {p : ι → ℝ} {r : ℝ}
    (hs : HasSum p r) (hm : ∀ i, MeasurableSet (A i))
    (hd : ∀ i j, i ≠ j → ∀ᵐ ω ∂law, ω ∈ A i → ω ∉ A j)
    (hp : ∀ i, p i ≤ law.real (A i)) (he : ∀ i, A i ⊆ S) :
    r ≤ law.real S := by
  apply le_of_tendsto' hs
  intro u
  have hd' : Set.Pairwise (↑u : Set ι) (fun i j => AEDisjoint law (A i) (A j)) := by
    intro i _ j _ hij
    have h₀ : ∀ᵐ ω ∂law, ω ∉ (A i ∩ A j) := by
      filter_upwards [hd i j hij] with ω hω
      exact fun h => hω h.1 h.2
    simpa [ae_iff,AEDisjoint] using h₀
  apply le_trans (sum_le_sum fun i _ => hp i)
  rw [←measureReal_biUnion_finset₀ (s := u) (f := A) hd' (fun i _ => (hm i).nullMeasurableSet)]
  exact measureReal_mono (Set.iUnion_subset fun i => Set.iUnion_subset fun _ => he i)

variable {m : ℕ} {D z : Fin (m+1) → ℕ} {a t : Fin (m+1) → ℝ}

lemma counts_lower (h : Schedule D t) (E : (Fin (m+1) → ℕ) → Prop) :
    arrivalMass D (increments D t) E ≤ law.real {ω | E (observations D t ω)} := by
  let A (z : Fin (m+1) → ℕ) := {ω | observations D t ω = cumulative D z ∧ E (cumulative D z)}
  refine family_lower A _ (weight_sum h.nonneg D E).hasSum ?_ ?_ ?_ ?_
  · intro z
    by_cases hE : E (cumulative D z)
    · simp only [A,hE,and_true]
      exact (measurableSet_singleton (cumulative D z)).preimage (observations_measurable D t)
    · simp [A,hE]
  · intro u v hne
    exact Eventually.of_forall fun _ hu hv => hne (cumulative_inj D (hu.1.symm.trans hv.1))
  · intro z
    unfold eventWeight
    split
    next hE =>
      rw [←full_mass D h.nonneg]
      apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [strict_ae] with ω hω hw
      exact ⟨past_counts h hw hω,hE⟩
    · exact measureReal_nonneg
  · intro z ω hw
    exact (congrArg E hw.1).mpr hw.2

lemma arrival_compl (D : Fin (m+1) → ℕ) (ha : ∀ i, 0 ≤ a i) (E : (Fin (m+1) → ℕ) → Prop) :
    arrivalMass D a (fun z => ¬ E z) = 1 - arrivalMass D a E := by
  have hs := (vector_sum a).sub (weight_sum ha D E).hasSum
  refine (tsum_congr ?_).trans hs.tsum_eq
  intro z
  by_cases he : E (cumulative D z) <;> simp [he,eventWeight]

lemma distribution (h : Schedule D t) (E : (Fin (m+1) → ℕ) → Prop) :
    law.real {ω | E (observations D t ω)} = arrivalMass D (increments D t) E := by
  have hE : MeasurableSet {ω | E (observations D t ω)} :=
    (Set.to_countable {z | E z}).measurableSet.preimage (observations_measurable D t)
  have hh := counts_lower h (fun z => ¬ E z)
  rw [arrival_compl D h.nonneg E] at hh
  change _ ≤ law.real {ω | E (observations D t ω)}ᶜ at hh
  rw [measureReal_compl hE,probReal_univ] at hh
  exact le_antisymm (by linarith only [hh]) (counts_lower h E)

end CliqueSubdivisions.Arrival.Exponential
