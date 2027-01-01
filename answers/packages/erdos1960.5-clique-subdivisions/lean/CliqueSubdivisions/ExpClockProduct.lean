module

public import CliqueSubdivisions.ExpClockState

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

variable {m : ℕ} {D z : Fin (m+1) → ℕ} {a t : Fin (m+1) → ℝ}

lemma past_transition (i : Fin (m+1)) (ha : 0 ≤ a i) (S : Set Ω) :
    past D a z (i.val+1) ∩ residual D a z (i.val+1) ⁻¹' S =
      past D a z i.val ∩ residual D a z i.val ⁻¹' transition (D i) (a i) (z i) S := by
  ext ω
  simp only [Set.mem_inter_iff,past_step,Set.mem_preimage,residual_step,transition,and_assoc]
  exact and_congr_right fun hp => and_congr_left' (past_increment i hp ha)

lemma prefix_mass (D : Fin (m+1) → ℕ) (ha : ∀ i, 0 ≤ a i) (z : Fin (m+1) → ℕ)
    (k : ℕ) (hk : k ≤ m+1) {S : Set Ω} (hS : MeasurableSet S) :
    law.real (past D a z k ∩ residual D a z k ⁻¹' S) =
      (∏ i ∈ before m k, poissonAtom (a i) (z i)) * law.real S := by
  induction k generalizing S with
  | zero =>
    have he : residual D a z 0 = id := funext (residual_zero D a z)
    simp [past,before_zero,he]
  | succ k ih =>
    let i : Fin (m+1) := ⟨k,hk⟩
    change law.real (past D a z (i.val+1) ∩ residual D a z (i.val+1) ⁻¹' S) =
      (∏ j ∈ before m (i.val+1), poissonAtom (a j) (z j)) * law.real S
    rw [past_transition i (ha i),ih (by omega) (transition_measurable _ _ _ hS),
      transition_prob _ _ (ha i) hS,before_step,prod_insert (self_not_before i)]
    ring

lemma full_mass (D : Fin (m+1) → ℕ) (ha : ∀ i, 0 ≤ a i) (z : Fin (m+1) → ℕ) :
    law.real (past D a z (m+1)) = poissonVector a z := by
  simpa [before_end,poissonVector] using prefix_mass D ha z (m+1) le_rfl MeasurableSet.univ

lemma count_eq_of_block {d b : ℕ} {t : ℝ} {ω : Ω}
    (h : StrictMono (fun j => Γ d j ω)) (hb : ω ∈ block d (intensity d t) b) :
    count d t ω = b := by
  have hex : ∃ k : ℕ, intensity d t < Γ d (k+1) ω := ⟨b,hb.2⟩
  rw [count,dite_eq_left hex,Nat.find_eq_iff]
  exact ⟨hb.2,fun j hj => not_lt.mpr ((h.monotone (show j+1 ≤ b from hj)).trans hb.1)⟩

def observations (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) (ω : Ω) (i : Fin (m+1)) :=
  count (D i) (t i) ω

lemma observations_measurable (D : Fin (m+1) → ℕ) (t : Fin (m+1) → ℝ) :
    Measurable (observations D t) :=
  Measurable.of_eval fun i =>
    (count_measurable (D i)).comp ((measurable_const (a := t i)).prodMk measurable_id)

lemma past_counts (h : Schedule D t) {ω : Ω} (hw : ω ∈ past D (increments D t) z (m+1))
    (hω : ∀ d : ℕ, StrictMono (fun b => Γ d b ω)) :
    observations D t ω = cumulative D z := by
  funext i
  have hb := hw i (by rw [before_end];exact mem_univ _)
  rw [partial_time h,partial_count] at hb
  exact count_eq_of_block (hω _) hb

end CliqueSubdivisions.Arrival.Exponential
