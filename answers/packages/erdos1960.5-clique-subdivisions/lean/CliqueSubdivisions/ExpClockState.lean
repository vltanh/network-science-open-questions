module

public import CliqueSubdivisions.ExpClockSchedule

@[expose] public section
open Finset Filter Topology
open scoped Classical
noncomputable section

namespace CliqueSubdivisions.Arrival.Exponential

open MeasureTheory ProbabilityTheory

variable {m : ℕ} {D z : Fin (m+1) → ℕ} {a : Fin (m+1) → ℝ}

/-- Streams at a prefix of the observations with prescribed increments. -/
def residual (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ) (z : Fin (m+1) → ℕ)
    (k : ℕ) (ω : Ω) : Ω := fun p =>
  advance p.1 (partialSum D a p.1 k) (partialSum D z p.1 k) ω p

def past (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ) (z : Fin (m+1) → ℕ)
    (k : ℕ) : Set Ω :=
  {ω | ∀ i ∈ before m k, ω ∈ block (D i) (partialSum D a (D i) (i.val+1))
    (partialSum D z (D i) (i.val+1))}

lemma gamma_residual (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ) (z : Fin (m+1) → ℕ)
    (d k b : ℕ) (ω : Ω) :
    Γ d (b+1) (residual D a z k ω) =
      Γ d (partialSum D z d k + (b+1)) ω - partialSum D a d k := by
  rw [← gamma_advance]
  rfl

lemma residual_zero (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ) (z : Fin (m+1) → ℕ)
    (ω : Ω) : residual D a z 0 ω = ω := by
  funext p
  obtain ⟨i,j⟩ := p
  cases j <;> simp [residual,advance,partial_zero,gamma_succ,gamma_zero,gap]

lemma residual_step (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ) (z : Fin (m+1) → ℕ)
    (i : Fin (m+1)) (ω : Ω) :
    residual D a z (i.val+1) ω =
      advance (D i) (a i) (z i) (residual D a z i.val ω) := by
  funext p
  obtain ⟨e,j⟩ := p
  by_cases he : e = D i
  · subst e
    cases j with
    | zero =>
      rw [residual]
      simp only [advance,↓reduceIte]
      rw [gamma_residual,partial_step,partial_step,add_assoc,sub_add_eq_sub_sub]
    | succ j => simp [residual,advance,partial_step,gap,Nat.add_assoc]
  · simp only [residual,advance,partial_other a he,partial_other z he,he,↓reduceIte]

lemma past_step (D : Fin (m+1) → ℕ) (a : Fin (m+1) → ℝ) (z : Fin (m+1) → ℕ)
    (i : Fin (m+1)) (ω : Ω) :
    ω ∈ past D a z (i.val+1) ↔ ω ∈ past D a z i.val ∧
    ω ∈ block (D i) (partialSum D a (D i) (i.val+1)) (partialSum D z (D i) (i.val+1)) := by
  simp only [past,Set.mem_ofPred_eq,before_step,Finset.forall_mem_insert]
  exact and_comm

lemma past_lower {k : ℕ} (hk : k ≤ m+1) {ω : Ω} (hw : ω ∈ past D a z k) (e : ℕ) :
    Γ e (partialSum D z e k) ω ≤ partialSum D a e k := by
  induction k with
  | zero => simp [partial_zero,gamma_zero]
  | succ k ih =>
    let i : Fin (m+1) := ⟨k,hk⟩
    obtain ⟨hp,hb⟩ := (past_step D a z i ω).mp hw
    by_cases he : e = D i
    · subst e
      exact hb.1
    · change Γ e (partialSum D z e (i.val+1)) ω ≤ partialSum D a e (i.val+1)
      rw [partial_other z he,partial_other a he]
      exact ih (by omega) hp

lemma past_increment (i : Fin (m+1)) {ω : Ω} (hw : ω ∈ past D a z i.val)
    (ha : 0 ≤ a i) :
    ω ∈ block (D i) (partialSum D a (D i) (i.val+1)) (partialSum D z (D i) (i.val+1)) ↔
    residual D a z i.val ω ∈ block (D i) (a i) (z i) := by
  rw [partial_step,partial_step]
  simp only [block,Set.mem_ofPred_eq,Nat.add_assoc,gamma_residual]
  refine and_congr ?_ (by constructor <;> intro h <;> linarith only [h])
  cases hj : z i with
  | zero =>
    have h := past_lower i.isLt.le hw (D i)
    simp only [Nat.add_zero,gamma_zero]
    exact iff_of_true (h.trans (le_add_of_nonneg_right ha)) ha
  | succ b =>
    rw [gamma_residual]
    constructor <;> intro h <;> linarith only [h]

end CliqueSubdivisions.Arrival.Exponential
