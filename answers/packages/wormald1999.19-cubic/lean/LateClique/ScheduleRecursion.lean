module

public import LateClique.HistoryDefs
public import LateClique.Identification

@[expose] public section
open Finset
open Real (exp log)
open scoped Classical
noncomputable section

namespace LateClique

variable {k d j i r : ℕ} {E U : EdgeSet k} {σ : Schedule k}

def stamp (j : ℕ) (p : Fin k × Fin k) (σ : Schedule k) : Schedule k :=
  (j,{p.1,p.2}) :: σ

@[simp] lemma schedule_empty (E : EdgeSet k) (j : ℕ) (f : Schedule k → ℝ) :
    scheduleMean E ∅ j f = f [] := by
  rw [scheduleMean,dite_eq_right (by simp)]

lemma schedule_step (E U : EdgeSet k) (j : ℕ) (f : Schedule k → ℝ) (h : 0 < #U+j) :
    scheduleMean E U j f =
      (outsidePairs j * scheduleMean E U (j-1) f +
        ∑ p ∈ U, scheduleMean E (U.erase p) j (f ∘ stamp j p)) / pairCount E U j := by
  by_cases hn : U.Nonempty
  · let g (p : Fin k × Fin k) := scheduleMean E (U.erase p) j (f ∘ stamp j p)
    rw [scheduleMean,dite_eq_left hn]
    congr 2
    · split
      · rename_i h0
        subst j
        simp [outsidePairs]
      rfl
    exact sum_attach U g
  have hz := not_nonempty_iff_eq_empty.mp hn
  subst U
  have hb : 0 < outsidePairs j := zero_lt_one.trans_le (outside_lower (by simp at h; omega))
  simp [pairCount,insidePairs,support,star,hb.ne']

lemma schedule_one (E U : EdgeSet k) (j : ℕ) :
    scheduleMean E U j (fun _ => 1) = tailProb E U j := by
  by_cases h : 0 < #U+j
  · rw [schedule_step E U j _ h,tail_live _ _ _ h]
    congr 2
    · by_cases hj : j = 0
      · simp [hj,outsidePairs]
      rw [schedule_one E U (j-1)]
    apply sum_congr rfl
    intro p hp
    exact schedule_one E (U.erase p) j
  have hz : U = ∅ := card_eq_zero.mp (by omega)
  simp [hz]
termination_by #U+j
decreasing_by
  · omega
  · rw [card_erase_of_mem hp]
    have := card_pos.mpr (show U.Nonempty from ⟨p,hp⟩)
    omega

lemma schedule_scale (E U : EdgeSet k) (j : ℕ) (c : ℝ) (f : Schedule k → ℝ) :
    scheduleMean E U j (fun σ => c * f σ) = c * scheduleMean E U j f := by
  by_cases h : 0 < #U+j
  · rw [schedule_step E U j _ h,schedule_step E U j f h,← mul_div_assoc,mul_add,mul_sum]
    congr 2
    · by_cases hj : j = 0
      · simp [hj,outsidePairs]
      rw [schedule_scale E U (j-1),mul_left_comm]
    apply sum_congr rfl
    intro p hp
    exact schedule_scale E (U.erase p) j c (f ∘ stamp j p)
  have hz : U = ∅ := card_eq_zero.mp (by omega)
  simp [hz]
termination_by #U+j
decreasing_by
  · omega
  · rw [card_erase_of_mem hp]
    have := card_pos.mpr (show U.Nonempty from ⟨p,hp⟩)
    omega

/-- A sum of tests can be taken inside the finite recurrence. -/
lemma schedule_sum {I : Type} (E U : EdgeSet k) (j : ℕ)
    (f : I → Schedule k → ℝ) (g : Schedule k → ℝ)
    (h : ∀ σ, HasSum (fun i => f i σ) (g σ)) :
    HasSum (fun i => scheduleMean E U j (f i)) (scheduleMean E U j g) := by
  by_cases ht : 0 < #U+j
  · have hout : HasSum (fun i => outsidePairs j * scheduleMean E U (j-1) (f i))
        (outsidePairs j * scheduleMean E U (j-1) g) := by
      by_cases hj : j = 0
      · simp [hj,outsidePairs]
      exact (schedule_sum E U (j-1) f g h).mul_left _
    have hin := hasSum_sum (s:=U) (f:=fun p i => scheduleMean E (U.erase p) j
        (f i ∘ stamp j p)) (a:=fun p => scheduleMean E (U.erase p) j (g ∘ stamp j p))
      (fun p hp => schedule_sum E (U.erase p) j (fun i => f i ∘ stamp j p)
        (g ∘ stamp j p) (fun σ => h _))
    rw [schedule_step E U j g ht]
    exact ((hout.add hin).div_const _).congr_fun fun i => schedule_step E U j _ ht
  have hz : U = ∅ := card_eq_zero.mp (by omega)
  simpa only [hz,schedule_empty] using h []
termination_by #U+j
decreasing_by
  · omega
  · rw [card_erase_of_mem hp]
    have := card_pos.mpr (show U.Nonempty from ⟨p,hp⟩)
    omega

end LateClique
