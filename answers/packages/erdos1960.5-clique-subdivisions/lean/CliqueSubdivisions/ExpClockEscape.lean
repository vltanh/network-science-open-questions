module

public import CliqueSubdivisions.ExpClockDistribution

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

lemma escape_above (d : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ ω ∂law, ∃ b : ℕ, a < Γ d b ω := by
  let S := {ω | ∃ b : ℕ, a < Γ d b ω}
  have hm : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun b => measurableSet_lt measurable_const (gamma_measurable d b)
  have hp : 1 ≤ law.real S := by
    refine family_lower (block d a) S (Histogram.atom_sum a) (block_measurable d a) ?_
      (fun b => (block_prob d b ha).ge) (fun b ω h => ⟨b+1,h.2⟩)
    intro i j hij
    filter_upwards [strict_ae] with ω hω hi hj
    rcases hij.lt_or_gt with h|h
    · exact hi.2.not_ge (((hω d).monotone (show i+1 ≤ j from h)).trans hj.1)
    exact hj.2.not_ge (((hω d).monotone (show j+1 ≤ i from h)).trans hi.1)
  rw [ae_iff]
  change law (Sᶜ) = 0
  rw [← measureReal_eq_zero_iff,measureReal_compl hm,probReal_univ,
    le_antisymm measureReal_le_one hp,sub_self]

lemma escape_ae : ∀ᵐ ω ∂law, ∀ d : ℕ, Tendsto (fun b => Γ d b ω) atTop atTop := by
  refine ae_all_iff.mpr fun d => ?_
  have he : ∀ᵐ ω ∂law, ∀ m : ℕ, ∃ b : ℕ, (m : ℝ) < Γ d b ω :=
    ae_all_iff.mpr fun m => escape_above d (Nat.cast_nonneg m)
  filter_upwards [he,strict_ae] with ω hω hs
  apply (hs d).monotone.tendsto_atTop_atTop
  intro a
  obtain ⟨m,hm⟩ := exists_nat_ge a
  obtain ⟨b,hb⟩ := hω m
  exact ⟨b,hm.trans hb.le⟩

lemma intensity_nonneg (d : ℕ) (t : ℝ) : 0 ≤ intensity d t := by
  unfold intensity
  positivity

lemma clock_threshold {d : ℕ} {ω : Ω}
    (hs : StrictMono (fun i => Γ d i ω))
    (he : Tendsto (fun i => Γ d i ω) atTop atTop) (b : ℕ) (t : ℝ) :
    Γ d b ω ≤ intensity d t ↔ b ≤ count d t ω := by
  obtain ⟨k,hk⟩ := (he.eventually (eventually_gt_atTop (intensity d t))).exists
  have hh : ∃ j, intensity d t < Γ d (j+1) ω := ⟨k,hk.trans (hs (Nat.lt_succ_self k))⟩
  rw [count,dite_eq_left hh]
  constructor
  · intro hl
    by_contra! hv
    exact (Nat.find_spec hh).not_ge
      ((hs.monotone (show Nat.find hh + 1 ≤ b from hv)).trans hl)
  · intro hl
    cases b with
    | zero => rw [gamma_zero];exact intensity_nonneg d t
    | succ i => exact le_of_not_gt (Nat.find_min hh (show i < Nat.find hh from hl))

lemma threshold_ae : ∀ᵐ ω ∂law, ∀ d b t, Γ d b ω ≤ intensity d t ↔ b ≤ count d t ω := by
  filter_upwards [strict_ae,escape_ae] with ω hs he
  exact fun d => clock_threshold (hs d) (he d)

end CliqueSubdivisions.Arrival.Exponential
